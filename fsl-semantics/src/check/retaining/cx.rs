// SPDX-License-Identifier: AGPL-3.0-or-later
//! The carried state of `PackageDeclarations::check_retaining_protocols`:
//! one field for each value assembly reads. Assembly takes them out and runs
//! on them as locals.

use super::super::*;
use super::claim_drafts::{ClaimScope, ReleasedTaskSets};
use super::environment::{Declarations, Environment, ModelRoots, ModelTables, Remaining, Spans};
use super::functions::PublishedFunctions;
use super::lowering::{AnchoredTimeSources, Lowered};
use super::records::{PublishedClaims, RecordedClauses, RecordedProtocols, Records};
use super::{Budget, CheckRun};
use crate::check::abstraction::ModelNames;
use crate::model::domain_package::DomainPackage;
use crate::model::normalize::EffectiveView;
use crate::value::layer::HeaderLayer;
use filament_checked::key::DeclarationKey;
use filament_checked::model::dispatch::DispatchTable;
use filament_exact::EffectiveId;
use filament_exact::{Meter, NodeKey};
use filament_semantic_value::selection::DefinitionRef;
use fsl_forms::{
    AbstractionDeclarationForm, CompositionDeclarationForm, ExpressionSpans,
    GuaranteeDeclarationForm, ProtocolDeclarationForm, VerificationPlanForm,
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

    pub(in crate::check) fn take(&mut self) -> T {
        self.0
            .take()
            .expect("a stage field is read once it is set and before it is moved on")
    }
}

#[derive(Default)]
pub(in crate::check) struct Cx<'a> {
    pub(in crate::check) limits: Late<CheckingLimits>,
    pub(in crate::check) reward_evaluator: Late<&'a dyn RewardEvaluator>,
    pub(in crate::check) protocol_check_refusals: Late<&'a mut Vec<ProtocolCheckRefusal>>,
    pub(in crate::check) checked_task_sets: Late<super::super::task_set::TaskSetsDraft>,
    pub(in crate::check) contract_meter: Late<Meter>,
    pub(in crate::check) regions: Late<DeclarationRegions>,
    pub(in crate::check) scope: Late<Scope>,
    pub(in crate::check) self_abstractions: Late<Vec<AbstractionDeclarationForm>>,
    pub(in crate::check) self_compositions: Late<Vec<CompositionDeclarationForm>>,
    pub(in crate::check) self_emit_unwritten_refinements: Late<bool>,
    pub(in crate::check) self_emit_unwritten_timed_members: Late<bool>,
    pub(in crate::check) self_function_sources: Late<BTreeMap<usize, Option<RawSourceRef>>>,
    pub(in crate::check) self_guarantees: Late<Vec<GuaranteeDeclarationForm>>,
    pub(in crate::check) self_inductions: Late<Vec<fsl_forms::InductionDeclarationForm>>,
    pub(in crate::check) self_profile_selections: Late<Vec<AuthoredProfileSelection>>,
    pub(in crate::check) self_protocols: Late<Vec<ProtocolDeclarationForm>>,
    pub(in crate::check) self_refinements: Late<Vec<RefinementDeclaration>>,
    pub(in crate::check) self_selected_rows: Late<crate::model::intake::SelectedExactRows>,
    pub(in crate::check) self_selected_views: Late<BTreeMap<String, EffectiveView>>,
    pub(in crate::check) self_source_owners: Late<BTreeMap<String, RawSourceRef>>,
    pub(in crate::check) self_sources: Late<Vec<RawSourceRef>>,
    pub(in crate::check) self_time_sources: Late<Vec<ModelTimeSource>>,
    pub(in crate::check) self_unit_alias_names: Late<BTreeSet<String>>,
    pub(in crate::check) self_verification_plans: Late<Vec<VerificationPlanForm>>,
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
        Late<fsl_semantics_library::library::extension::SelectedDefinitions>,
    pub(in crate::check) extension_selections: Late<Vec<DefinitionRef>>,
    pub(in crate::check) form_spans: Late<Vec<Option<fsl_forms::DeclarationSpans>>>,
    pub(in crate::check) header_layers: Late<Vec<HeaderLayer>>,
    pub(in crate::check) model_names: Late<PackageTable<ModelNames>>,
    pub(in crate::check) model_non_owners: Late<PackageTable<BTreeSet<Identifier>>>,
    pub(in crate::check) model_objects: Late<ModelTypeTable>,
    pub(in crate::check) model_owners: Late<ModelTypeTable>,
    pub(in crate::check) model_populations:
        Late<PackageTable<BTreeMap<Identifier, PopulationDomain>>>,
    pub(in crate::check) model_root_locations: Late<Vec<Location>>,
    pub(in crate::check) model_roots: Late<Vec<NodeKey>>,
    pub(in crate::check) model_selections: Late<Vec<DomainPackageRef>>,
    pub(in crate::check) models: Late<Vec<AdmittedModel>>,
    pub(in crate::check) object_nodes: Late<BTreeMap<DeclarationKey, NodeKey>>,
    pub(in crate::check) object_types: Late<BTreeMap<DeclarationKey, EffectiveId>>,
    pub(in crate::check) operation_bodies: Late<Option<Vec<CheckedOperationBody>>>,
    pub(in crate::check) operation_effects: Late<Option<Vec<OperationFrameFact>>>,
    pub(in crate::check) owner_types: Late<BTreeMap<DeclarationKey, EffectiveId>>,
    pub(in crate::check) package_name: Late<String>,
    pub(in crate::check) population_bounds: Late<Vec<CheckedPopulationBound>>,
    pub(in crate::check) population_keys: Late<BTreeMap<DeclarationKey, PopulationDomain>>,
    pub(in crate::check) predicate_names: Late<BTreeSet<String>>,
    pub(in crate::check) protocol_population_types:
        Late<BTreeMap<NodeKey, (DeclarationKey, Vec<EffectiveId>)>>,
    pub(in crate::check) site_spans: Late<BTreeMap<String, ExpressionSpans>>,
    pub(in crate::check) source: Late<RawSourceRef>,
    pub(in crate::check) source_object_identity_fields: Late<BTreeMap<DeclarationKey, Vec<String>>>,
    pub(in crate::check) source_packages: Late<Vec<DomainPackage>>,
    pub(in crate::check) synthesized_spans: Late<BTreeMap<usize, Span>>,
    pub(in crate::check) temporal_subject_aliases: Late<BTreeMap<String, String>>,
    pub(in crate::check) type_spans: Late<BTreeMap<String, Span>>,
    pub(in crate::check) time_units: Late<crate::check::time_units::TimeUnits>,
    pub(in crate::check) hybrid_claim_sites: Late<Vec<crate::check::ClauseSite>>,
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
    pub(in crate::check) checked_node_keys:
        Late<BTreeMap<filament_checked::BodyLookupKey, crate::check::lowering::CheckedNodeKeys>>,
    pub(in crate::check) dispatch_producer_decisions:
        Late<BTreeMap<(NodeKey, Location), ir::DispatchProducerDecision>>,
    pub(in crate::check) equality_producer_data:
        Late<BTreeMap<(NodeKey, Location), ir::EqualityProducerData>>,
    pub(in crate::check) equality_producer_identities:
        Late<BTreeMap<(NodeKey, Location), ir::EqualityProducerIdentity>>,
    pub(in crate::check) identities: Late<Vec<Option<NodeKey>>>,
    pub(in crate::check) lowered_protocol_members:
        Late<BTreeMap<String, crate::check::lowering::AdmittedProtocolMembers>>,
    pub(in crate::check) model_correspondence:
        Late<filament_checked::model::correspondence::ModelCorrespondence>,
    pub(in crate::check) operation_frames: Late<Vec<CheckedOperationFrame>>,
    pub(in crate::check) parameter_spans: Late<BTreeMap<(NodeKey, filament_exact::Origin), Span>>,
    pub(in crate::check) semantic_graph: Late<SemanticGraph>,
    pub(in crate::check) source_parameter_nodes: Late<BTreeMap<(NodeKey, String, String), NodeKey>>,
    pub(in crate::check) use_captures: Late<crate::check::lowering::use_capture::Captures>,
    pub(in crate::check) lowered_syntheses: Late<Vec<NodeKey>>,
    pub(in crate::check) lowered_relations: Late<Vec<crate::check::lowering::LoweredStepRelation>>,
    pub(in crate::check) evaluation_units: Late<FormedUnits>,
    pub(in crate::check) function_formed: Late<Vec<FormedUnits>>,
    pub(in crate::check) occurrences: Late<family::DeclarationOccurrences<Location>>,
    pub(in crate::check) checked_hybrid_claim_list: Late<Vec<hybrid::CheckedHybridClaim>>,
    pub(in crate::check) checked_hybrid_models: Late<Vec<hybrid::CheckedHybridModel>>,
    pub(in crate::check) checked_hybrid_syntheses:
        Late<Vec<hybrid_synthesis::CheckedHybridSynthesis>>,
    pub(in crate::check) checked_relations: Late<Vec<hyper_clause::RelationDraft>>,
    pub(in crate::check) probabilistic_model: Late<probabilistic::ProbabilisticModelDraft>,
    pub(in crate::check) checked_protocols: Late<Vec<protocol_clause::ProtocolDraft>>,
    pub(in crate::check) protocol_bindings: Late<Vec<Vec<protocol_clause::BoundAttempt>>>,
    pub(in crate::check) protocol_places: Late<Vec<Option<usize>>>,
    pub(in crate::check) refinements: Late<Vec<RefinementDraft>>,
    pub(in crate::check) timed_models: Late<Vec<super::super::timed_model::TimedModelDraft>>,
    pub(in crate::check) operation_clauses:
        Late<Vec<filament_checked::model::operation_clause::CheckedOperationClause>>,
    pub(in crate::check) terminals: Late<Vec<terminal::TerminalDraft>>,
    pub(in crate::check) type_invariants: Late<Vec<type_invariant::TypeInvariantDraft>>,
    pub(in crate::check) contract_diagnostics: Late<crate::family::DiagnosticSink>,
    pub(in crate::check) function_check_modes: Late<BTreeMap<usize, CheckMode>>,
    pub(in crate::check) type_nodes: Late<Vec<(NodeKey, CheckedTypeNode)>>,
}

impl<'a> Cx<'a> {
    pub(in crate::check) fn new(
        remaining: Remaining<()>,
        run: CheckRun<'a>,
        protocol_check_refusals: &'a mut Vec<ProtocolCheckRefusal>,
    ) -> Self {
        let CheckRun {
            mode: _,
            limits,
            cancel: _,
            reward_evaluator,
            policy: _,
        } = run;
        let Remaining {
            declarations,
            regions,
        } = remaining;
        let Declarations {
            abstractions: self_abstractions,
            alias_names: _,
            clock_reading: _,
            clock_units: _,
            compositions: self_compositions,
            dimension_equivalences: _,
            emit_unwritten_protocols: _,
            emit_unwritten_refinements: self_emit_unwritten_refinements,
            emit_unwritten_timed_members: self_emit_unwritten_timed_members,
            extension_forms: _,
            function_sources: self_function_sources,
            guarantees: self_guarantees,
            inductions: self_inductions,
            held_extensions: _,
            hybrid_claims: _,
            hybrids: _,
            hyper_clauses: _,
            native_names: _,
            nominal_spans: _,
            probabilistic: _,
            profile_selections: self_profile_selections,
            protocol_attempts: _,
            protocols: self_protocols,
            refinement_internals: _,
            refinement_support: _,
            refinements: self_refinements,
            selected_rows: self_selected_rows,
            selected_views: self_selected_views,
            source_owners: self_source_owners,
            sources: self_sources,
            state_graph_claims: _,
            synthesis_forms: _,
            task_set_forms: _,
            temporal_clauses: _,
            temporal_selections: _,
            terminals: _,
            time_sources: (),
            unit_alias_names: self_unit_alias_names,
            units: _,
            verification_plans: self_verification_plans,
        } = declarations;
        Self {
            limits: Late::new(limits),
            reward_evaluator: Late::new(reward_evaluator),
            protocol_check_refusals: Late::new(protocol_check_refusals),
            self_abstractions: Late::new(self_abstractions),
            self_compositions: Late::new(self_compositions),
            self_emit_unwritten_refinements: Late::new(self_emit_unwritten_refinements),
            self_emit_unwritten_timed_members: Late::new(self_emit_unwritten_timed_members),
            self_function_sources: Late::new(self_function_sources),
            self_guarantees: Late::new(self_guarantees),
            self_inductions: Late::new(self_inductions),
            self_profile_selections: Late::new(self_profile_selections),
            self_protocols: Late::new(self_protocols),
            self_refinements: Late::new(self_refinements),
            self_selected_rows: Late::new(self_selected_rows),
            self_selected_views: Late::new(self_selected_views),
            self_source_owners: Late::new(self_source_owners),
            self_sources: Late::new(self_sources),
            self_unit_alias_names: Late::new(self_unit_alias_names),
            self_verification_plans: Late::new(self_verification_plans),
            regions: Late::new(regions),
            ..Self::default()
        }
    }

    /// Move the Environment stage's output into the fields the later stages
    /// read.
    pub(in crate::check) fn take_environment(
        &mut self,
        environment: Environment<ClaimScope>,
        spans: Spans,
    ) {
        let Environment {
            scope,
            signatures: _,
            model_function_bodies: _,
            package_unit_ids: _,
            models,
            model_clauses: _,
            model_inputs: _,
            model_versions: _,
            dispatch_tables,
            pending_types: _,
            checked_syntheses,
            synthesis_nodes: _,
            operation_bodies,
            operation_effects,
            population_targets: _,
            result_population_targets: _,
            predicate_names,
            temporal_subject_aliases,
            source,
            owner: _,
            source_owners: _,
            source_packages,
            source_object_identity_fields,
            package_name,
            embedding,
            form_spans,
            function_parameter_spans: _,
            synthesized_spans,
            clause_declaration_spans,
            protocol_profile: _,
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
        self.scope = Late::new(scope.into_scope());
        self.models = Late::new(models);
        self.dispatch_tables = Late::new(dispatch_tables);
        self.checked_syntheses = Late::new(checked_syntheses);
        self.operation_bodies = Late::new(operation_bodies);
        self.operation_effects = Late::new(operation_effects);
        self.predicate_names = Late::new(predicate_names);
        self.temporal_subject_aliases = Late::new(temporal_subject_aliases);
        self.source = Late::new(source);
        self.source_packages = Late::new(source_packages);
        self.source_object_identity_fields = Late::new(source_object_identity_fields);
        self.package_name = Late::new(package_name);
        self.embedding = Late::new(embedding);
        self.form_spans = Late::new(form_spans);
        self.synthesized_spans = Late::new(synthesized_spans);
        self.clause_declaration_spans = Late::new(clause_declaration_spans);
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

    /// Move the published functions and the budget the Functions stage opened
    /// into the fields assembly reads.
    pub(in crate::check) fn take_functions(
        &mut self,
        functions: PublishedFunctions,
        budget: Budget,
    ) {
        let PublishedFunctions {
            drafts,
            function_check_modes,
            type_nodes,
        } = functions;
        let Budget {
            contract_meter,
            contract_limits: _,
            contract_diagnostics,
            contract_scopes: _,
            nodes_used: _,
        } = budget;
        self.drafts = Late::new(drafts);
        self.function_check_modes = Late::new(function_check_modes);
        self.type_nodes = Late::new(type_nodes);
        self.contract_meter = Late::new(contract_meter);
        self.contract_diagnostics = Late::new(contract_diagnostics);
    }

    /// Move the protocols and clauses the Records stage returned, and the
    /// refusals kept on the unit, into the fields assembly reads.
    pub(in crate::check) fn take_protocols(
        &mut self,
        protocols: RecordedProtocols,
        clauses: RecordedClauses,
        unit_refusals: Vec<SemanticCheckRefusal>,
    ) {
        let RecordedProtocols {
            checked_protocols,
            protocol_bindings,
            protocol_places,
            refinements,
        } = protocols;
        let RecordedClauses {
            operation_clauses,
            type_invariants,
            terminals,
            timed_models,
        } = clauses;
        self.checked_protocols = Late::new(checked_protocols);
        self.protocol_bindings = Late::new(protocol_bindings);
        self.protocol_places = Late::new(protocol_places);
        self.refinements = Late::new(refinements);
        self.operation_clauses = Late::new(operation_clauses);
        self.type_invariants = Late::new(type_invariants);
        self.terminals = Late::new(terminals);
        self.timed_models = Late::new(timed_models);
        self.unit_refusals = Late::new(unit_refusals);
    }

    /// Move the published claim drafts and the released task sets into the
    /// fields assembly reads.
    pub(in crate::check) fn take_claims(
        &mut self,
        claims: PublishedClaims,
        task_sets: ReleasedTaskSets,
    ) {
        let PublishedClaims {
            checked_relations,
            checked_hybrid_models,
            checked_hybrid_claim_list,
            checked_hybrid_syntheses,
            time_units,
        } = claims;
        self.checked_relations = Late::new(checked_relations);
        self.checked_hybrid_models = Late::new(checked_hybrid_models);
        self.checked_hybrid_claim_list = Late::new(checked_hybrid_claim_list);
        self.checked_hybrid_syntheses = Late::new(checked_hybrid_syntheses);
        self.time_units = Late::new(time_units);
        self.checked_task_sets = Late::new(task_sets.into_task_sets());
    }

    /// Move the Records stage's output into the fields assembly reads.
    pub(in crate::check) fn take_records(&mut self, records: Records) {
        let Records {
            requirements,
            state_clauses,
            temporal_clauses,
            temporal_clause_facts,
            hyper_nodes,
            hyper_clause_facts,
            finite_hyper_nodes,
            state_graph_nodes,
            state_graph_claim_facts,
            probabilistic_model,
            hybrid_claim_sites,
        } = records;
        self.requirements = Late::new(requirements);
        self.state_clauses = Late::new(state_clauses);
        self.temporal_clauses = Late::new(temporal_clauses);
        self.temporal_clause_facts = Late::new(temporal_clause_facts);
        self.hyper_nodes = Late::new(hyper_nodes);
        self.hyper_clause_facts = Late::new(hyper_clause_facts);
        self.finite_hyper_nodes = Late::new(finite_hyper_nodes);
        self.state_graph_nodes = Late::new(state_graph_nodes);
        self.state_graph_claim_facts = Late::new(state_graph_claim_facts);
        self.probabilistic_model = Late::new(probabilistic_model);
        self.hybrid_claim_sites = Late::new(hybrid_claim_sites);
    }

    /// Move the Lowering stage's output into the fields the later stages
    /// read.
    pub(in crate::check) fn take_lowered(
        &mut self,
        lowered: Lowered,
        time_sources: AnchoredTimeSources,
    ) {
        let Lowered {
            occurrences,
            evaluation_units,
            function_formed,
            semantic_graph,
            checked_node_keys,
            parameter_spans,
            source_parameter_nodes,
            use_captures,
            equality_producer_data,
            equality_producer_identities,
            dispatch_producer_decisions,
            model_correspondence,
            identities,
            operation_frames,
            lowered_protocol_members,
            lowered_relations,
            lowered_syntheses,
        } = lowered;
        self.occurrences = Late::new(occurrences);
        self.evaluation_units = Late::new(evaluation_units);
        self.function_formed = Late::new(function_formed);
        self.semantic_graph = Late::new(semantic_graph);
        self.checked_node_keys = Late::new(checked_node_keys);
        self.parameter_spans = Late::new(parameter_spans);
        self.source_parameter_nodes = Late::new(source_parameter_nodes);
        self.use_captures = Late::new(use_captures);
        self.equality_producer_data = Late::new(equality_producer_data);
        self.equality_producer_identities = Late::new(equality_producer_identities);
        self.dispatch_producer_decisions = Late::new(dispatch_producer_decisions);
        self.model_correspondence = Late::new(model_correspondence);
        self.identities = Late::new(identities);
        self.operation_frames = Late::new(operation_frames);
        self.lowered_protocol_members = Late::new(lowered_protocol_members);
        self.lowered_relations = Late::new(lowered_relations);
        self.lowered_syntheses = Late::new(lowered_syntheses);
        self.self_time_sources = Late::new(time_sources.into_time_sources());
    }
}
