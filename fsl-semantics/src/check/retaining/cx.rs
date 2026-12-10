// SPDX-License-Identifier: AGPL-3.0-or-later
//! The carried state of `PackageDeclarations::check_retaining_protocols`
//! (QSL-4184): every local that crosses a stage boundary, one field each.
//! A stage takes the fields it reads out of the state, runs the original
//! statements on them as locals, and puts back the ones a later stage reads.

use super::super::*;
use crate::check::abstraction::ModelNames;
use crate::check::check::{StagedTypes, UntypedMember};
use crate::check::model_spelling::ModelSpellings;
use crate::check::timed_model::TimedDrafts;
use crate::library::extension::HeldExtensions;
use crate::model::accounting::NormalizationMeter;
use crate::model::domain_package::DomainPackage;
use crate::model::intake::SelectedModel;
use crate::model::normalize::EffectiveView;
use crate::value::definition::AdmittedIeeeProfile;
use crate::value::definition::DefinitionReference;
use crate::value::layer::HeaderLayer;
use crate::value::member::TypeArgumentAlias;
use filament_checked::integer_division::AdmittedIntegerDivision;
use filament_checked::key::DeclarationKey;
use filament_checked::model::dispatch::DispatchTable;
use filament_checked::model::operation::OperationTable;
use filament_contract_model::{CheckedExtensionDefinition, CheckedOperationEffectRow};
use filament_contract_model::{
    SelectedExactDeclarationRow, SelectedExactFieldRow, SelectedTupleDeclarationRow,
};
use filament_exact::EffectiveId;
use filament_exact::{Meter, NodeKey, ScalarLimits};
use filament_semantic_value::declaration::PendingTypeEnvironment;
use filament_semantic_value::declaration::TypeEnvironment;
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
    pub(in crate::check) mode: Late<CheckMode>,
    pub(in crate::check) limits: Late<CheckingLimits>,
    pub(in crate::check) cancel: Late<Cancel>,
    pub(in crate::check) reward_evaluator: Late<&'a dyn RewardEvaluator>,
    pub(in crate::check) independent_protocols: Late<bool>,
    pub(in crate::check) continue_state_clause_refusals: Late<bool>,
    pub(in crate::check) protocol_check_refusals: Late<&'a mut Vec<ProtocolCheckRefusal>>,
    pub(in crate::check) checked_task_sets: Late<super::super::task_set::TaskSetsDraft>,
    pub(in crate::check) contract_meter: Late<Meter>,
    pub(in crate::check) contract_meter_limits: Late<ScalarLimits>,
    pub(in crate::check) model_function_bodies: Late<Vec<bool>>,
    pub(in crate::check) package_unit_ids: Late<Vec<filament_exact::UnitId>>,
    pub(in crate::check) refusals: Late<Vec<SemanticCheckRefusal>>,
    pub(in crate::check) regions: Late<DeclarationRegions>,
    pub(in crate::check) scope: Late<Scope>,
    pub(in crate::check) self_abstractions: Late<Vec<AbstractionDeclarationForm>>,
    pub(in crate::check) self_alias_names: Late<BTreeMap<String, AliasKind>>,
    pub(in crate::check) self_aliases: Late<Vec<(String, ValueType)>>,
    pub(in crate::check) self_clause_declaration_spans:
        Late<BTreeMap<usize, (Span, Option<RawSourceRef>)>>,
    pub(in crate::check) self_clock_reading: Late<Vec<ClockReadingDeclaration>>,
    pub(in crate::check) self_clock_units: Late<Vec<ClockUnitSelection>>,
    pub(in crate::check) self_compositions: Late<Vec<CompositionDeclarationForm>>,
    pub(in crate::check) self_decimal_literal_limits: Late<DecimalLiteralLimits>,
    pub(in crate::check) self_declared_site_spans: Late<BTreeMap<String, ExpressionSpans>>,
    pub(in crate::check) self_declared_type_spans: Late<BTreeMap<String, Span>>,
    pub(in crate::check) self_dimension_equivalences: Late<Vec<DimensionEquivalence>>,
    pub(in crate::check) self_dispatch_operations: Late<Vec<DispatchOperation>>,
    pub(in crate::check) self_dispatch_tables: Late<Vec<DispatchTable>>,
    pub(in crate::check) self_embedding: Late<Option<Arc<SourceMap>>>,
    pub(in crate::check) self_emit_unwritten_protocols: Late<bool>,
    pub(in crate::check) self_emit_unwritten_refinements: Late<bool>,
    pub(in crate::check) self_emit_unwritten_timed_members: Late<bool>,
    pub(in crate::check) self_enums: Late<Vec<EnumBinding>>,
    pub(in crate::check) self_execution_point_keys: Late<BTreeSet<String>>,
    pub(in crate::check) self_extension_forms: Late<Vec<ExtensionForm>>,
    pub(in crate::check) self_function_modes: Late<BTreeMap<String, CheckMode>>,
    pub(in crate::check) self_function_selections: Late<BTreeMap<usize, AuthoredProfileSelection>>,
    pub(in crate::check) self_function_sources: Late<BTreeMap<usize, Option<RawSourceRef>>>,
    pub(in crate::check) self_functions: Late<Vec<FunctionDeclaration>>,
    pub(in crate::check) self_guarantees: Late<Vec<GuaranteeDeclarationForm>>,
    pub(in crate::check) self_inductions: Late<Vec<fsl_forms::InductionDeclarationForm>>,
    pub(in crate::check) self_header_layers: Late<Vec<HeaderLayer>>,
    pub(in crate::check) self_held_extensions: Late<HeldExtensions>,
    pub(in crate::check) self_hybrid_claims: Late<Vec<HybridClaimDeclaration>>,
    pub(in crate::check) self_hybrids: Late<Vec<HybridDeclaration>>,
    pub(in crate::check) self_hyper_clauses: Late<Vec<HyperDeclaration>>,
    pub(in crate::check) self_ieee_profile: Late<Option<AdmittedIeeeProfile>>,
    pub(in crate::check) self_imports: Late<BTreeMap<String, AdmittedImport>>,
    pub(in crate::check) self_integer_division: Late<Option<AdmittedIntegerDivision>>,
    pub(in crate::check) self_model_clauses: Late<BTreeMap<usize, ModelClause>>,
    pub(in crate::check) self_model_inputs: Late<ModelInputs>,
    pub(in crate::check) self_model_operations: Late<Vec<String>>,
    pub(in crate::check) self_model_records: Late<ModelRecords>,
    pub(in crate::check) self_model_spellings: Late<ModelSpellings>,
    pub(in crate::check) self_model_type_aliases: Late<BTreeMap<String, TypeArgumentAlias>>,
    pub(in crate::check) self_models: Late<Vec<AdmittedModel>>,
    pub(in crate::check) self_native_names: Late<BTreeSet<String>>,
    pub(in crate::check) self_nominal_spans: Late<BTreeMap<NodeKey, Span>>,
    pub(in crate::check) self_operation_clauses: Late<Vec<OperationClauseDeclaration>>,
    pub(in crate::check) self_operations: Late<OperationTable>,
    pub(in crate::check) self_package_name: Late<String>,
    pub(in crate::check) self_pending_types: Late<Option<StagedTypes>>,
    pub(in crate::check) self_probabilistic: Late<Vec<ProbabilisticDeclaration>>,
    pub(in crate::check) self_profile_selections: Late<Vec<AuthoredProfileSelection>>,
    pub(in crate::check) self_protocol_attempts: Late<Vec<Vec<AttemptDeclaration>>>,
    pub(in crate::check) self_protocol_profile: Late<Option<DefinitionReference>>,
    pub(in crate::check) self_protocols: Late<Vec<ProtocolDeclarationForm>>,
    pub(in crate::check) self_refinement_internals: Late<Option<serde_json::Value>>,
    pub(in crate::check) self_refinement_support: Late<RefinementSupport>,
    pub(in crate::check) self_refinements: Late<Vec<RefinementDeclaration>>,
    pub(in crate::check) self_relationships: Late<Relationships>,
    pub(in crate::check) self_resolved_signatures: Late<ResolvedSignatures>,
    pub(in crate::check) self_selected_exact_identity_rows:
        Late<(Vec<SelectedExactDeclarationRow>, Vec<SelectedExactFieldRow>)>,
    pub(in crate::check) self_selected_tuple_declaration_rows:
        Late<Vec<SelectedTupleDeclarationRow>>,
    pub(in crate::check) self_selected_views: Late<BTreeMap<String, EffectiveView>>,
    pub(in crate::check) self_source: Late<RawSourceRef>,
    pub(in crate::check) self_source_object_identity_fields:
        Late<BTreeMap<DeclarationKey, Vec<String>>>,
    pub(in crate::check) self_source_owners: Late<BTreeMap<String, RawSourceRef>>,
    pub(in crate::check) self_sources: Late<Vec<RawSourceRef>>,
    pub(in crate::check) self_state_clauses: Late<Vec<StateClauseDeclaration>>,
    pub(in crate::check) self_state_graph_claims: Late<Vec<StateGraphDeclaration>>,
    pub(in crate::check) self_synthesis_forms: Late<Vec<SynthesisForm>>,
    pub(in crate::check) self_synthesized_spans: Late<BTreeMap<usize, Span>>,
    pub(in crate::check) self_task_set_forms: Late<Vec<TaskSetDeclaration>>,
    pub(in crate::check) self_temporal_clauses: Late<Vec<TemporalDeclaration>>,
    pub(in crate::check) self_temporal_selections: Late<Vec<TemporalSelection>>,
    pub(in crate::check) self_terminals: Late<Vec<TerminalClauseDeclaration>>,
    pub(in crate::check) self_time_sources: Late<Vec<ModelTimeSource>>,
    pub(in crate::check) self_type_invariants: Late<Vec<TypeInvariantDeclaration>>,
    pub(in crate::check) self_types: Late<TypeEnvironment>,
    pub(in crate::check) self_unit_alias_names: Late<BTreeSet<String>>,
    pub(in crate::check) self_units: Late<UnitGraph>,
    pub(in crate::check) self_untyped_members: Late<Vec<UntypedMember>>,
    pub(in crate::check) self_variant_types: Late<Vec<VariantTypeDeclaration>>,
    pub(in crate::check) self_verification_plans: Late<Vec<VerificationPlanForm>>,
    pub(in crate::check) task_sets_admitted: Late<bool>,
    pub(in crate::check) timed_drafts: Late<TimedDrafts>,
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
    pub(in crate::check) extension_definitions: Late<Vec<CheckedExtensionDefinition>>,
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
        Late<PackageTable<BTreeMap<Identifier, state_clause::PopulationDomain>>>,
    pub(in crate::check) model_root_locations: Late<Vec<Location>>,
    pub(in crate::check) model_roots: Late<Vec<NodeKey>>,
    pub(in crate::check) model_selections: Late<Vec<DomainPackageRef>>,
    pub(in crate::check) model_versions: Late<BTreeMap<String, String>>,
    pub(in crate::check) models: Late<Vec<AdmittedModel>>,
    pub(in crate::check) object_nodes: Late<BTreeMap<DeclarationKey, NodeKey>>,
    pub(in crate::check) object_types: Late<BTreeMap<DeclarationKey, EffectiveId>>,
    pub(in crate::check) operation_bodies: Late<Option<Vec<CheckedOperationBody>>>,
    pub(in crate::check) operation_effects: Late<Option<Vec<CheckedOperationEffectRow>>>,
    pub(in crate::check) owner: Late<SourceOwner>,
    pub(in crate::check) owner_types: Late<BTreeMap<DeclarationKey, EffectiveId>>,
    pub(in crate::check) package_name: Late<String>,
    pub(in crate::check) pending_types:
        Late<Option<std::cell::RefCell<PendingTypeEnvironment<'static>>>>,
    pub(in crate::check) population_bounds: Late<Vec<CheckedPopulationBound>>,
    pub(in crate::check) population_keys:
        Late<BTreeMap<DeclarationKey, state_clause::PopulationDomain>>,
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
    pub(in crate::check) synthesis_nodes: Late<u64>,
    pub(in crate::check) synthesized_spans: Late<BTreeMap<usize, Span>>,
    pub(in crate::check) temporal_subject_aliases: Late<BTreeMap<String, String>>,
    pub(in crate::check) type_spans: Late<BTreeMap<String, Span>>,
    pub(in crate::check) claims: Late<Vec<claims::ValueClaim>>,
    pub(in crate::check) time_units: Late<crate::check::time_units::TimeUnits>,
    pub(in crate::check) hybrid_claim_sites: Late<Vec<crate::check::ClauseSite>>,
    pub(in crate::check) clause_populations: Late<
        BTreeMap<NodeKey, std::collections::BTreeSet<crate::check::state_clause::PopulationDomain>>,
    >,
    pub(in crate::check) contract_populations: Late<
        BTreeMap<
            (filament_exact::EffectiveId, String),
            std::collections::BTreeSet<crate::check::state_clause::PopulationDomain>,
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
    pub(in crate::check) model_correspondence: Late<identity::ModelCorrespondence>,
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
    pub(in crate::check) type_nodes: Late<Vec<(NodeKey, identity::CheckedTypeNode)>>,
}

impl<'a> Cx<'a> {
    #[allow(
        clippy::too_many_arguments,
        reason = "the one constructor of the carried state, called once with the check's own parameters"
    )]
    pub(in crate::check) fn new(
        parts: PackageDeclarations,
        mode: CheckMode,
        limits: CheckingLimits,
        cancel: Cancel,
        reward_evaluator: &'a dyn RewardEvaluator,
        independent_protocols: bool,
        continue_state_clause_refusals: bool,
        protocol_check_refusals: &'a mut Vec<ProtocolCheckRefusal>,
    ) -> Self {
        let PackageDeclarations {
            abstractions: self_abstractions,
            alias_names: self_alias_names,
            aliases: self_aliases,
            clause_declaration_spans: self_clause_declaration_spans,
            clock_reading: self_clock_reading,
            clock_units: self_clock_units,
            compositions: self_compositions,
            decimal_literal_limits: self_decimal_literal_limits,
            declared_site_spans: self_declared_site_spans,
            declared_type_spans: self_declared_type_spans,
            dimension_equivalences: self_dimension_equivalences,
            dispatch_operations: self_dispatch_operations,
            dispatch_tables: self_dispatch_tables,
            embedding: self_embedding,
            emit_unwritten_protocols: self_emit_unwritten_protocols,
            emit_unwritten_refinements: self_emit_unwritten_refinements,
            emit_unwritten_timed_members: self_emit_unwritten_timed_members,
            enums: self_enums,
            execution_point_keys: self_execution_point_keys,
            extension_forms: self_extension_forms,
            function_modes: self_function_modes,
            function_selections: self_function_selections,
            function_sources: self_function_sources,
            functions: self_functions,
            guarantees: self_guarantees,
            inductions: self_inductions,
            header_layers: self_header_layers,
            held_extensions: self_held_extensions,
            hybrid_claims: self_hybrid_claims,
            hybrids: self_hybrids,
            hyper_clauses: self_hyper_clauses,
            ieee_profile: self_ieee_profile,
            imports: self_imports,
            integer_division: self_integer_division,
            model_clauses: self_model_clauses,
            model_inputs: self_model_inputs,
            model_operations: self_model_operations,
            model_records: self_model_records,
            model_spellings: self_model_spellings,
            model_type_aliases: self_model_type_aliases,
            models: self_models,
            native_names: self_native_names,
            nominal_spans: self_nominal_spans,
            operation_clauses: self_operation_clauses,
            operations: self_operations,
            package_name: self_package_name,
            pending_types: self_pending_types,
            probabilistic: self_probabilistic,
            profile_selections: self_profile_selections,
            protocol_attempts: self_protocol_attempts,
            protocol_profile: self_protocol_profile,
            protocols: self_protocols,
            refinement_internals: self_refinement_internals,
            refinement_support: self_refinement_support,
            refinements: self_refinements,
            relationships: self_relationships,
            resolved_signatures: self_resolved_signatures,
            selected_exact_identity_rows: self_selected_exact_identity_rows,
            selected_tuple_declaration_rows: self_selected_tuple_declaration_rows,
            selected_views: self_selected_views,
            source: self_source,
            source_object_identity_fields: self_source_object_identity_fields,
            source_owners: self_source_owners,
            sources: self_sources,
            state_clauses: self_state_clauses,
            state_graph_claims: self_state_graph_claims,
            synthesis_forms: self_synthesis_forms,
            synthesized_spans: self_synthesized_spans,
            task_set_forms: self_task_set_forms,
            temporal_clauses: self_temporal_clauses,
            temporal_selections: self_temporal_selections,
            terminals: self_terminals,
            time_sources: self_time_sources,
            type_invariants: self_type_invariants,
            types: self_types,
            unit_alias_names: self_unit_alias_names,
            units: self_units,
            untyped_members: self_untyped_members,
            variant_types: self_variant_types,
            verification_plans: self_verification_plans,
            ..
        } = parts;
        Self {
            mode: Late::new(mode),
            limits: Late::new(limits),
            cancel: Late::new(cancel),
            reward_evaluator: Late::new(reward_evaluator),
            independent_protocols: Late::new(independent_protocols),
            continue_state_clause_refusals: Late::new(continue_state_clause_refusals),
            protocol_check_refusals: Late::new(protocol_check_refusals),
            self_abstractions: Late::new(self_abstractions),
            self_alias_names: Late::new(self_alias_names),
            self_aliases: Late::new(self_aliases),
            self_clause_declaration_spans: Late::new(self_clause_declaration_spans),
            self_clock_reading: Late::new(self_clock_reading),
            self_clock_units: Late::new(self_clock_units),
            self_compositions: Late::new(self_compositions),
            self_decimal_literal_limits: Late::new(self_decimal_literal_limits),
            self_declared_site_spans: Late::new(self_declared_site_spans),
            self_declared_type_spans: Late::new(self_declared_type_spans),
            self_dimension_equivalences: Late::new(self_dimension_equivalences),
            self_dispatch_operations: Late::new(self_dispatch_operations),
            self_dispatch_tables: Late::new(self_dispatch_tables),
            self_embedding: Late::new(self_embedding),
            self_emit_unwritten_protocols: Late::new(self_emit_unwritten_protocols),
            self_emit_unwritten_refinements: Late::new(self_emit_unwritten_refinements),
            self_emit_unwritten_timed_members: Late::new(self_emit_unwritten_timed_members),
            self_enums: Late::new(self_enums),
            self_execution_point_keys: Late::new(self_execution_point_keys),
            self_extension_forms: Late::new(self_extension_forms),
            self_function_modes: Late::new(self_function_modes),
            self_function_selections: Late::new(self_function_selections),
            self_function_sources: Late::new(self_function_sources),
            self_functions: Late::new(self_functions),
            self_guarantees: Late::new(self_guarantees),
            self_inductions: Late::new(self_inductions),
            self_header_layers: Late::new(self_header_layers),
            self_held_extensions: Late::new(self_held_extensions),
            self_hybrid_claims: Late::new(self_hybrid_claims),
            self_hybrids: Late::new(self_hybrids),
            self_hyper_clauses: Late::new(self_hyper_clauses),
            self_ieee_profile: Late::new(self_ieee_profile),
            self_imports: Late::new(self_imports),
            self_integer_division: Late::new(self_integer_division),
            self_model_clauses: Late::new(self_model_clauses),
            self_model_inputs: Late::new(self_model_inputs),
            self_model_operations: Late::new(self_model_operations),
            self_model_records: Late::new(self_model_records),
            self_model_spellings: Late::new(self_model_spellings),
            self_model_type_aliases: Late::new(self_model_type_aliases),
            self_models: Late::new(self_models),
            self_native_names: Late::new(self_native_names),
            self_nominal_spans: Late::new(self_nominal_spans),
            self_operation_clauses: Late::new(self_operation_clauses),
            self_operations: Late::new(self_operations),
            self_package_name: Late::new(self_package_name),
            self_pending_types: Late::new(self_pending_types),
            self_probabilistic: Late::new(self_probabilistic),
            self_profile_selections: Late::new(self_profile_selections),
            self_protocol_attempts: Late::new(self_protocol_attempts),
            self_protocol_profile: Late::new(self_protocol_profile),
            self_protocols: Late::new(self_protocols),
            self_refinement_internals: Late::new(self_refinement_internals),
            self_refinement_support: Late::new(self_refinement_support),
            self_refinements: Late::new(self_refinements),
            self_relationships: Late::new(self_relationships),
            self_resolved_signatures: Late::new(self_resolved_signatures),
            self_selected_exact_identity_rows: Late::new(self_selected_exact_identity_rows),
            self_selected_tuple_declaration_rows: Late::new(self_selected_tuple_declaration_rows),
            self_selected_views: Late::new(self_selected_views),
            self_source: Late::new(self_source),
            self_source_object_identity_fields: Late::new(self_source_object_identity_fields),
            self_source_owners: Late::new(self_source_owners),
            self_sources: Late::new(self_sources),
            self_state_clauses: Late::new(self_state_clauses),
            self_state_graph_claims: Late::new(self_state_graph_claims),
            self_synthesis_forms: Late::new(self_synthesis_forms),
            self_synthesized_spans: Late::new(self_synthesized_spans),
            self_task_set_forms: Late::new(self_task_set_forms),
            self_temporal_clauses: Late::new(self_temporal_clauses),
            self_temporal_selections: Late::new(self_temporal_selections),
            self_terminals: Late::new(self_terminals),
            self_time_sources: Late::new(self_time_sources),
            self_type_invariants: Late::new(self_type_invariants),
            self_types: Late::new(self_types),
            self_unit_alias_names: Late::new(self_unit_alias_names),
            self_units: Late::new(self_units),
            self_untyped_members: Late::new(self_untyped_members),
            self_variant_types: Late::new(self_variant_types),
            self_verification_plans: Late::new(self_verification_plans),
            ..Self::default()
        }
    }
}
