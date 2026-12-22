// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Environment stage of the checking pass: the scope, signatures and
//! model tables that the later stages type against.

use super::super::stage_exec::StageExec;
use super::super::*;
use super::admission::Admitted;
use super::CheckRun;
use crate::check::abstraction::ModelNames;
use crate::check::check::StagedTypes;
use crate::check::timed_model::TimedDrafts;
use crate::library::extension::HeldExtensions;
use crate::model::normalize::EffectiveView;
use filament_checked::key::DeclarationKey;
use filament_checked::model::dispatch::DispatchTable;
use filament_exact::{EffectiveId, NodeKey};
use filament_semantic_value::selection::DefinitionRef;
use filament_semantic_value::unit::UnitGraph;
use fsl_forms::{
    AbstractionDeclarationForm, CompositionDeclarationForm, ExtensionForm,
    GuaranteeDeclarationForm, ProtocolDeclarationForm, SynthesisForm, VerificationPlanForm,
};
use fsl_foundation::selection::AuthoredProfileSelection;
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::Span;

/// What the later stages type against.
pub(in crate::check) struct Environment<S = Scope> {
    pub(in crate::check) scope: S,
    pub(in crate::check) signatures: Signatures,
    /// By function index, whether its body is typed in model context.
    pub(in crate::check) model_function_bodies: Vec<bool>,
    pub(in crate::check) package_unit_ids: Vec<filament_exact::UnitId>,
    pub(in crate::check) models: Vec<AdmittedModel>,
    pub(in crate::check) model_tables: ModelTables,
    pub(in crate::check) model_roots: ModelRoots,
    pub(in crate::check) model_clauses: BTreeMap<usize, ModelClause>,
    pub(in crate::check) model_inputs: Option<(
        Vec<crate::model::intake::SelectedModel>,
        BTreeMap<String, String>,
        crate::model::accounting::NormalizationSteps,
    )>,
    /// The selected version of each model, by identity.
    pub(in crate::check) model_versions: BTreeMap<String, String>,
    pub(in crate::check) dispatch_tables: Vec<DispatchTable>,
    pub(in crate::check) staged_types: Option<StagedTypes>,
    pub(in crate::check) checked_syntheses: Vec<CheckedSynthesis>,
    /// The nodes the synthesis claim bodies used.
    pub(in crate::check) synthesis_nodes: u64,
    pub(in crate::check) operation_bodies: Option<Vec<CheckedOperationBody>>,
    pub(in crate::check) operation_effects: Option<Vec<OperationFrameFact>>,
    /// The object type of each `Population<T>[N]` parameter, by function.
    pub(in crate::check) population_targets: Vec<Vec<Option<EffectiveId>>>,
    /// The object type of each `Population<T>[N]` result, by function.
    pub(in crate::check) result_population_targets: Vec<Option<EffectiveId>>,
    pub(in crate::check) predicate_names: BTreeSet<String>,
    /// The model alias of each temporal clause's subject.
    pub(in crate::check) temporal_subject_aliases: BTreeMap<String, String>,
    pub(in crate::check) source: RawSourceRef,
    pub(in crate::check) owner: SourceOwner,
    pub(in crate::check) source_owners: BTreeMap<String, SourceOwner>,
    pub(in crate::check) source_packages: Vec<crate::model::domain_package::DomainPackage>,
    pub(in crate::check) source_object_identity_fields: BTreeMap<DeclarationKey, Vec<String>>,
    pub(in crate::check) package_name: String,
    pub(in crate::check) embedding: Option<std::sync::Arc<fsl_foundation::source_map::SourceMap>>,
    pub(in crate::check) form_spans: Vec<Option<fsl_forms::DeclarationSpans>>,
    pub(in crate::check) function_parameter_spans: Vec<Option<Vec<Span>>>,
    pub(in crate::check) synthesized_spans: BTreeMap<usize, Span>,
    pub(in crate::check) clause_declaration_spans: BTreeMap<usize, (Span, Option<RawSourceRef>)>,
    pub(in crate::check) protocol_profile: Option<crate::value::definition::DefinitionReference>,
    pub(in crate::check) header_layers: Vec<crate::value::layer::HeaderLayer>,
    pub(in crate::check) extension_selections: Vec<DefinitionRef>,
    pub(in crate::check) extension_definitions: crate::library::extension::SelectedDefinitions,
}

impl<S> Environment<S> {
    /// This environment with its scope handed to `map` and replaced by what
    /// it returns.
    pub(in crate::check) fn try_map_scope<T, E>(
        self,
        map: impl FnOnce(S) -> Result<T, E>,
    ) -> Result<Environment<T>, E> {
        let Environment {
            scope,
            signatures,
            model_function_bodies,
            package_unit_ids,
            models,
            model_tables,
            model_roots,
            model_clauses,
            model_inputs,
            model_versions,
            dispatch_tables,
            staged_types,
            checked_syntheses,
            synthesis_nodes,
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
        } = self;
        Ok(Environment {
            scope: map(scope)?,
            signatures,
            model_function_bodies,
            package_unit_ids,
            models,
            model_tables,
            model_roots,
            model_clauses,
            model_inputs,
            model_versions,
            dispatch_tables,
            staged_types,
            checked_syntheses,
            synthesis_nodes,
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
        })
    }
}

/// The declarations the stages after Environment read. [`build`] consumes the
/// others, so a later stage cannot name them. `T` is the time sources, which
/// [`Remaining::hand_over_time_sources`] moves out.
pub(in crate::check) struct Declarations<T = Vec<ModelTimeSource>> {
    pub(in crate::check) abstractions: Vec<AbstractionDeclarationForm>,
    pub(in crate::check) alias_names: BTreeMap<String, AliasKind>,
    pub(in crate::check) clock_reading: Vec<ClockReadingDeclaration>,
    pub(in crate::check) clock_units: Vec<ClockUnitSelection>,
    pub(in crate::check) compositions: Vec<CompositionDeclarationForm>,
    pub(in crate::check) dimension_equivalences: Vec<DimensionEquivalence>,
    pub(in crate::check) emit_unwritten_protocols: bool,
    pub(in crate::check) emit_unwritten_refinements: bool,
    pub(in crate::check) emit_unwritten_timed_members: bool,
    pub(in crate::check) extension_forms: Vec<ExtensionForm>,
    pub(in crate::check) function_sources: BTreeMap<usize, Option<RawSourceRef>>,
    pub(in crate::check) guarantees: Vec<GuaranteeDeclarationForm>,
    pub(in crate::check) inductions: Vec<fsl_forms::InductionDeclarationForm>,
    pub(in crate::check) held_extensions: HeldExtensions,
    pub(in crate::check) hybrid_claims: Vec<HybridClaimDeclaration>,
    pub(in crate::check) hybrids: Vec<HybridDeclaration>,
    pub(in crate::check) hyper_clauses: Vec<HyperDeclaration>,
    pub(in crate::check) native_names: BTreeSet<String>,
    pub(in crate::check) nominal_spans: BTreeMap<NodeKey, Span>,
    pub(in crate::check) probabilistic: Vec<ProbabilisticDeclaration>,
    pub(in crate::check) profile_selections: Vec<AuthoredProfileSelection>,
    pub(in crate::check) protocol_attempts: Vec<Vec<AttemptDeclaration>>,
    pub(in crate::check) protocols: Vec<ProtocolDeclarationForm>,
    pub(in crate::check) refinement_internals: Option<serde_json::Value>,
    pub(in crate::check) refinement_support: RefinementSupport,
    pub(in crate::check) refinements: Vec<RefinementDeclaration>,
    pub(in crate::check) selected_rows: crate::model::intake::SelectedExactRows,
    pub(in crate::check) selected_views: BTreeMap<String, EffectiveView>,
    pub(in crate::check) source_owners: BTreeMap<String, RawSourceRef>,
    pub(in crate::check) sources: Vec<RawSourceRef>,
    pub(in crate::check) state_graph_claims: Vec<StateGraphDeclaration>,
    pub(in crate::check) synthesis_forms: Vec<SynthesisForm>,
    pub(in crate::check) task_set_forms: Vec<TaskSetDeclaration>,
    pub(in crate::check) temporal_clauses: Vec<TemporalDeclaration>,
    pub(in crate::check) temporal_selections: Vec<TemporalSelection>,
    pub(in crate::check) terminals: Vec<TerminalClauseDeclaration>,
    pub(in crate::check) time_sources: T,
    pub(in crate::check) unit_alias_names: BTreeSet<String>,
    pub(in crate::check) units: UnitGraph,
    pub(in crate::check) verification_plans: Vec<VerificationPlanForm>,
}

/// What only the Functions stage takes: the functions it consumes and the
/// admission context it opens the budget on.
pub(in crate::check) struct FunctionInputs {
    pub(in crate::check) functions: Vec<FunctionDeclaration>,
    pub(in crate::check) function_modes: BTreeMap<String, CheckMode>,
    pub(in crate::check) function_selections: BTreeMap<usize, AuthoredProfileSelection>,
    pub(in crate::check) exec: StageExec,
}

/// What only the Clauses stage takes.
pub(in crate::check) struct ClauseInputs {
    pub(in crate::check) state_clauses: Vec<StateClauseDeclaration>,
    pub(in crate::check) operation_clauses: Vec<OperationClauseDeclaration>,
    pub(in crate::check) type_invariants: Vec<TypeInvariantDeclaration>,
    pub(in crate::check) timed_drafts: TimedDrafts,
}

/// The rest of the admitted unit, for the stages from Functions on.
pub(in crate::check) struct Remaining<T = Vec<ModelTimeSource>> {
    pub(in crate::check) declarations: Declarations<T>,
    pub(in crate::check) regions: DeclarationRegions,
}

impl Remaining {
    /// Move the time sources out, for the Lowering stage to anchor. What is
    /// left has no list to read them from.
    pub(in crate::check) fn hand_over_time_sources(self) -> (Remaining<()>, Vec<ModelTimeSource>) {
        let Remaining {
            declarations,
            regions,
        } = self;
        let Declarations {
            abstractions,
            alias_names,
            clock_reading,
            clock_units,
            compositions,
            dimension_equivalences,
            emit_unwritten_protocols,
            emit_unwritten_refinements,
            emit_unwritten_timed_members,
            extension_forms,
            function_sources,
            guarantees,
            inductions,
            held_extensions,
            hybrid_claims,
            hybrids,
            hyper_clauses,
            native_names,
            nominal_spans,
            probabilistic,
            profile_selections,
            protocol_attempts,
            protocols,
            refinement_internals,
            refinement_support,
            refinements,
            selected_rows,
            selected_views,
            source_owners,
            sources,
            state_graph_claims,
            synthesis_forms,
            task_set_forms,
            temporal_clauses,
            temporal_selections,
            terminals,
            time_sources,
            unit_alias_names,
            units,
            verification_plans,
        } = declarations;
        let declarations = Declarations {
            abstractions,
            alias_names,
            clock_reading,
            clock_units,
            compositions,
            dimension_equivalences,
            emit_unwritten_protocols,
            emit_unwritten_refinements,
            emit_unwritten_timed_members,
            extension_forms,
            function_sources,
            guarantees,
            inductions,
            held_extensions,
            hybrid_claims,
            hybrids,
            hyper_clauses,
            native_names,
            nominal_spans,
            probabilistic,
            profile_selections,
            protocol_attempts,
            protocols,
            refinement_internals,
            refinement_support,
            refinements,
            selected_rows,
            selected_views,
            source_owners,
            sources,
            state_graph_claims,
            synthesis_forms,
            task_set_forms,
            temporal_clauses,
            temporal_selections,
            terminals,
            time_sources: (),
            unit_alias_names,
            units,
            verification_plans,
        };
        let remaining = Remaining {
            declarations,
            regions,
        };
        (remaining, time_sources)
    }
}

/// The task sets as admission built them, which the Claim families stage
/// takes.
pub(in crate::check) struct AdmittedTaskSets {
    /// The task sets and the claims over them.
    pub(in crate::check) drafts: task_set::TaskSetsDraft,
    /// Whether the unit's header admits its task sets.
    pub(in crate::check) admitted: bool,
}

/// The source spans that later stages read and add to.
pub(in crate::check) struct Spans {
    pub(in crate::check) site_spans: BTreeMap<String, fsl_forms::ExpressionSpans>,
    pub(in crate::check) type_spans: BTreeMap<String, Span>,
}

/// The tables read out of the admitted models.
pub(in crate::check) struct ModelTables {
    pub(in crate::check) model_objects: ModelTypeTable,
    pub(in crate::check) object_types: BTreeMap<DeclarationKey, EffectiveId>,
    pub(in crate::check) model_owners: ModelTypeTable,
    pub(in crate::check) owner_types: BTreeMap<DeclarationKey, EffectiveId>,
    pub(in crate::check) model_non_owners: PackageTable<BTreeSet<Identifier>>,
    pub(in crate::check) model_names: PackageTable<ModelNames>,
    pub(in crate::check) model_populations: PackageTable<BTreeMap<Identifier, PopulationDomain>>,
    pub(in crate::check) population_bounds: Vec<CheckedPopulationBound>,
    pub(in crate::check) population_keys: BTreeMap<DeclarationKey, PopulationDomain>,
    pub(in crate::check) protocol_population_types:
        BTreeMap<NodeKey, (DeclarationKey, Vec<EffectiveId>)>,
    pub(in crate::check) declaration_keys: BTreeSet<DeclarationKey>,
    pub(in crate::check) object_nodes: BTreeMap<DeclarationKey, NodeKey>,
}

/// The selected model packages, with one root key and location each.
pub(in crate::check) struct ModelRoots {
    pub(in crate::check) model_selections: Vec<DomainPackageRef>,
    pub(in crate::check) model_roots: Vec<NodeKey>,
    pub(in crate::check) model_root_locations: Vec<Location>,
}

/// The parameter targets and the result targets, by function.
type PopulationTargets = (Vec<Vec<Option<EffectiveId>>>, Vec<Option<EffectiveId>>);

/// The environment, its spans, and what the later stages take.
type BuiltEnvironment = (
    Environment,
    Spans,
    FunctionInputs,
    ClauseInputs,
    AdmittedTaskSets,
    Remaining,
);

/// Build the environment of `admitted`'s declarations.
///
/// This consumes `admitted`. Later stages read what it takes from the
/// declarations in the [`Environment`] and [`Spans`], and the rest in
/// [`FunctionInputs`], [`ClauseInputs`], [`AdmittedTaskSets`] and
/// [`Remaining`].
///
/// # Errors
///
/// The refusals of the first of these steps that refuses: signatures, the
/// IEEE profile, synthesis forms, dispatch declarations, model selections,
/// model clause indices, population parameter and result types.
pub(in crate::check) fn build(
    admitted: Admitted,
    run: &CheckRun<'_>,
) -> Result<BuiltEnvironment, Vec<SemanticCheckRefusal>> {
    let Admitted {
        mut declarations,
        mut exec,
        timed_drafts,
        regions,
        checked_task_sets,
        task_sets_admitted,
    } = admitted;
    let package_unit_ids = declarations.model_spellings.package_unit_ids();
    let scope = scope(&mut declarations, &exec)?;
    let model_function_bodies = model_function_bodies(&declarations);
    let dispatch_tables = std::mem::take(&mut declarations.dispatch_tables);
    let (scope, signatures) = signatures(
        scope,
        &declarations,
        crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage()),
    )?;
    let (checked_syntheses, synthesis_nodes) = synthesis::check_forms(
        &declarations.synthesis_forms,
        synthesis::SynthesisCheckContext {
            scope: &scope,
            signatures: &signatures,
            source: &declarations.source,
            source_owners: &declarations.source_owners,
            package_name: &declarations.package_name,
            profile_selections: &declarations.profile_selections,
            models: &declarations.models,
            hybrid_models: &declarations
                .hybrids
                .iter()
                .map(|declaration| declaration.form.name.name.clone())
                .collect(),
            probabilistic: &declarations.probabilistic,
            time_sources: &declarations.time_sources,
            hybrids: &declarations.hybrids,
            dispatch_tables: &dispatch_tables,
            sealing_exec: &mut exec,
            limits: run.limits,
        },
    )?;
    dispatch_declarations(&scope, &signatures, &dispatch_tables)?;
    let spans = spans(&mut declarations);
    let source = declarations.source.clone();
    let owner = node_key::SourceOwner::from(&source);
    let source_owners = declarations
        .source_owners
        .iter()
        .map(|(name, source)| (name.clone(), node_key::SourceOwner::from(source)))
        .collect();
    let form_spans = declarations
        .functions
        .iter()
        .map(|function| function.spans().cloned())
        .collect();
    let function_parameter_spans = declarations
        .functions
        .iter()
        .map(|function| function.parameter_spans().map(<[_]>::to_vec))
        .collect();
    let source_packages = declarations
        .models
        .iter()
        .filter_map(|model| model.source_package().cloned())
        .collect();
    let (extension_selections, extension_definitions) = extensions(&declarations.held_extensions);
    let models = std::mem::take(&mut declarations.models);
    let exact = crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage());
    let stop_location = root(Origin::Expression);
    let stopped = |stop: filament_exact::Stop| {
        vec![crate::check::stage_exec::stop_refusal(
            &stop_location,
            &stop,
        )]
    };
    let operation_effects = operation_frame_facts(&models, &source, exact).map_err(&stopped)?;
    let model_inputs = declarations.model_inputs.take();
    let model_versions = model_inputs
        .as_ref()
        .map(|(_, versions, _)| versions.clone())
        .unwrap_or_default();
    let staged_types = declarations.staged_types.take();
    // FSpec FR-490: the model alias of each temporal clause's subject, and
    // the unit's `predicate` declarations.
    let temporal_subject_aliases = declarations
        .temporal_clauses
        .iter()
        .filter_map(|clause| {
            Some((
                clause.form.name.name.clone(),
                SourceCheckedGraph::subject_alias_of(&clause.form.over.value_type.head)?,
            ))
        })
        .collect();
    let predicate_names = declarations
        .functions
        .iter()
        .filter(|function| function.kind() == fsl_forms::DeclarationKind::Predicate)
        .map(|function| function.name.clone())
        .collect();
    let model_tables = model_tables(&models, exact).map_err(&stopped)?;
    let model_roots = model_roots(&models, exact)?;
    if let Some((&index, _)) = declarations
        .model_clauses
        .range(declarations.functions.len()..)
        .next()
    {
        return Err(vec![invalid_dispatch(
            root(Origin::Expression),
            InvalidDispatchDeclaration::ModelClauseOutOfRange { index },
        )]);
    }
    let model_clauses = std::mem::take(&mut declarations.model_clauses);
    let operation_bodies =
        operation_body_facts(&models, &model_clauses, &source, exact).map_err(&stopped)?;
    let (population_targets, result_population_targets) =
        population_targets(&scope, &declarations.functions, exact)?;
    let environment = Environment {
        scope,
        signatures,
        model_function_bodies,
        package_unit_ids,
        models,
        model_tables,
        model_roots,
        model_clauses,
        model_inputs,
        model_versions,
        dispatch_tables,
        staged_types,
        checked_syntheses,
        synthesis_nodes,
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
        source_object_identity_fields: std::mem::take(
            &mut declarations.source_object_identity_fields,
        ),
        package_name: std::mem::take(&mut declarations.package_name),
        embedding: declarations.embedding.take(),
        form_spans,
        function_parameter_spans,
        synthesized_spans: std::mem::take(&mut declarations.synthesized_spans),
        clause_declaration_spans: std::mem::take(&mut declarations.clause_declaration_spans),
        protocol_profile: declarations.protocol_profile.take(),
        header_layers: std::mem::take(&mut declarations.header_layers),
        extension_selections,
        extension_definitions,
    };
    let (declarations, function_inputs, clause_inputs) =
        later_declarations(declarations, exec, timed_drafts);
    let remaining = Remaining {
        declarations,
        regions,
    };
    let task_sets = AdmittedTaskSets {
        drafts: checked_task_sets,
        admitted: task_sets_admitted,
    };
    Ok((
        environment,
        spans,
        function_inputs,
        clause_inputs,
        task_sets,
        remaining,
    ))
}

/// Splits off what the Functions and Clauses stages take and what the later
/// stages read.
/// The pattern names every field, so a new one must be placed.
fn later_declarations(
    declarations: PackageDeclarations,
    exec: StageExec,
    timed_drafts: TimedDrafts,
) -> (Declarations, FunctionInputs, ClauseInputs) {
    let PackageDeclarations {
        authoring: _,
        staged_types: _,
        model_inputs: _,
        selected_rows,
        source: _,
        sources,
        source_owners,
        function_sources,
        package_name: _,
        protocol_profile: _,
        header_layers: _,
        source_object_identity_fields: _,
        types: _,
        model_records: _,
        relationships: _,
        operations: _,
        enums: _,
        variant_types: _,
        untyped_members: _,
        aliases: _,
        unit_alias_names,
        model_type_aliases: _,
        model_spellings: _,
        alias_names,
        native_names,
        model_operations: _,
        functions,
        ieee_profile: _,
        decimal_literal_limits: _,
        integer_division: _,
        dispatch_operations: _,
        dispatch_tables: _,
        models: _,
        model_clauses: _,
        function_modes,
        resolved_signatures: _,
        declared_type_spans: _,
        declared_site_spans: _,
        synthesized_spans: _,
        source_operation_spans: _,
        clause_declaration_spans: _,
        embedding: _,
        units,
        nominal_spans,
        imports: _,
        function_selections,
        state_clauses,
        execution_point_keys: _,
        protocols,
        protocol_attempts,
        temporal_clauses,
        abstractions,
        guarantees,
        inductions,
        compositions,
        probabilistic,
        state_graph_claims,
        synthesis_forms,
        temporal_selections,
        timed_forms: _,
        clock_reading,
        dimension_equivalences,
        task_set_forms,
        verification_plans,
        time_sources,
        profile_selections,
        hyper_clauses,
        operation_clauses,
        type_invariants,
        terminals,
        emit_unwritten_timed_members,
        refinements,
        hybrids,
        extension_forms,
        held_extensions,
        hybrid_claims,
        refinement_internals,
        clock_units,
        refinement_support,
        emit_unwritten_refinements,
        emit_unwritten_protocols,
        operation_bodies: _,
        operation_body_sources: _,
        selected_views,
        identity: _,
    } = declarations;
    let later = Declarations {
        abstractions,
        alias_names,
        clock_reading,
        clock_units,
        compositions,
        dimension_equivalences,
        emit_unwritten_protocols,
        emit_unwritten_refinements,
        emit_unwritten_timed_members,
        extension_forms,
        function_sources,
        guarantees,
        inductions,
        held_extensions,
        hybrid_claims,
        hybrids,
        hyper_clauses,
        native_names,
        nominal_spans,
        probabilistic,
        profile_selections,
        protocol_attempts,
        protocols,
        refinement_internals,
        refinement_support,
        refinements,
        selected_rows,
        selected_views,
        source_owners,
        sources,
        state_graph_claims,
        synthesis_forms,
        task_set_forms,
        temporal_clauses,
        temporal_selections,
        terminals,
        time_sources,
        unit_alias_names,
        units,
        verification_plans,
    };
    let function_inputs = FunctionInputs {
        functions,
        function_modes,
        function_selections,
        exec,
    };
    let clause_inputs = ClauseInputs {
        state_clauses,
        operation_clauses,
        type_invariants,
        timed_drafts,
    };
    (later, function_inputs, clause_inputs)
}

/// The package scope the declarations resolve against, with the object
/// types that are symmetric in it.
fn scope(
    declarations: &mut PackageDeclarations,
    exec: &crate::check::stage_exec::StageExec,
) -> Result<Scope, Vec<SemanticCheckRefusal>> {
    let (bounds, storage) = (exec.bounds(), exec.storage());
    let location = root(Origin::Expression);
    let stopped = |stop| vec![crate::check::stage_exec::stop_refusal(&location, &stop)];
    let complete_value = declarations
        .function_selections
        .values()
        .any(state_clause::is_complete_value)
        || declarations
            .state_clauses
            .iter()
            .any(|clause| state_clause::is_complete_value(&clause.selection));
    // Model intake currently admits only `filament.model.complete/v1`.
    // Carry that selection into S3 so the inherited-edge rule is
    // confined to a package with an admitted model.
    let complete_model = !declarations.models.is_empty();
    let mut scope = Scope::new(
        std::mem::take(&mut declarations.types),
        std::mem::take(&mut declarations.operations),
        std::mem::take(&mut declarations.enums),
        std::mem::take(&mut declarations.aliases),
        std::mem::take(&mut declarations.model_operations),
        std::mem::take(&mut declarations.ieee_profile),
        std::mem::take(&mut declarations.dispatch_operations),
        bounds,
        storage,
    )
    .map_err(stopped)?
    .with_variant_types(
        std::mem::take(&mut declarations.variant_types),
        bounds,
        storage,
    )
    .map_err(stopped)?
    .with_untyped_members(std::mem::take(&mut declarations.untyped_members))
    .with_model_spellings(std::mem::take(&mut declarations.model_spellings))
    .with_source_owners(declarations.source_owners.clone())
    .with_primary_source(declarations.source.clone())
    .with_type_argument_aliases(
        declarations.unit_alias_names.clone(),
        declarations.model_type_aliases.clone(),
    )
    .with_model_records(std::mem::take(&mut declarations.model_records))
    .with_unit_bounds(&declarations.models, bounds, storage)
    .map_err(stopped)?
    .with_relationships(std::mem::take(&mut declarations.relationships))
    .with_imports(std::mem::take(&mut declarations.imports))
    .with_integer_division(std::mem::take(&mut declarations.integer_division))
    .with_complete_value(complete_value)
    .with_decimal_literal_limits(declarations.decimal_literal_limits)
    .with_known_populations(refinement::population_names(&declarations.models))
    .with_clock_places(&declarations.models)
    .with_clock_place_keys(
        &declarations.models,
        &declarations.time_sources,
        &declarations.package_name,
        bounds,
        storage,
    )
    .map_err(stopped)?
    .with_clock_reading(
        declarations
            .clock_reading
            .iter()
            .map(|declaration| declaration.function.name.clone())
            .collect(),
    )
    .with_history_names(refinement::history_names(&declarations.refinements))
    .with_complete_model(complete_model)
    .with_model_ports(
        declarations
            .models
            .iter()
            .flat_map(AdmittedModel::port_roles)
            .collect(),
    )
    .with_declared_units(&declarations.units, bounds, storage)
    .map_err(|error| match error {
        filament_semantic_value::declaration::EnvironmentError::Stopped(stop) => stopped(stop),
        failure @ filament_semantic_value::declaration::EnvironmentError::Failure(_) => {
            vec![crate::check::type_admission_refusal(failure)]
        }
    })?
    .with_protocols(
        declarations
            .protocols
            .iter()
            .map(|protocol| protocol.name.name.as_str()),
    );
    scope.authoring = declarations.authoring.take();
    let mut symmetric_objects = std::collections::BTreeMap::new();
    for model in &declarations.models {
        symmetric_objects.extend(
            model
                .symmetric_object_types(|sub, sup| {
                    scope.types().conforms(sub, sup, bounds, storage)
                })
                .map_err(&stopped)?,
        );
    }
    Ok(scope.with_symmetric_objects(symmetric_objects))
}

/// The functions each clause, claim and declaration outside the functions
/// calls, under the model header; empty without it.
fn model_context_calls(declarations: &PackageDeclarations) -> Vec<String> {
    let model_selected = crate::value::layer::HeaderLayer::closure(&declarations.header_layers)
        .contains(&crate::value::layer::HeaderLayer::ModelComplete);
    let mut model_context_calls = Vec::new();
    if model_selected {
        for clause in &declarations.state_clauses {
            model_context_calls.extend(layer::called_functions(&clause.body));
        }
        for clause in &declarations.operation_clauses {
            model_context_calls.extend(layer::called_functions(&clause.clause.expression));
        }
        for temporal in &declarations.temporal_clauses {
            add_temporal_model_calls(&temporal.form, &mut model_context_calls);
        }
        for claim in &declarations.state_graph_claims {
            let mut include_predicate = |predicate: &fsl_forms::StateGraphPredicateForm| {
                for operand in &predicate.operands {
                    model_context_calls.extend(layer::called_functions(&operand.expression));
                }
                for scope in &predicate.scopes {
                    for (_, value) in scope {
                        model_context_calls.extend(layer::called_functions(&value.expression));
                    }
                }
            };
            match &claim.form.kind {
                fsl_forms::StateGraphClaimKind::Possible { target } => {
                    include_predicate(target);
                }
                fsl_forms::StateGraphClaimKind::AlwaysPossible { from, target } => {
                    if let Some(from) = from {
                        include_predicate(from);
                    }
                    include_predicate(target);
                }
                fsl_forms::StateGraphClaimKind::UniquePath { from, to } => {
                    include_predicate(from);
                    include_predicate(to);
                }
            }
        }
        for invariant in &declarations.type_invariants {
            model_context_calls.extend(layer::called_functions(&invariant.invariant.expression));
        }
        for terminal in &declarations.terminals {
            if let terminal::TerminalClauseKind::When { predicate, .. } = &terminal.kind {
                model_context_calls.extend(layer::called_functions(&predicate.expression));
            }
        }
        for claim in &declarations.hybrid_claims {
            add_temporal_model_calls(&claim.form, &mut model_context_calls);
        }
        for hybrid in &declarations.hybrids {
            if let Some(initial) = &hybrid.form.initial {
                for entry in &initial.entries {
                    model_context_calls
                        .extend(layer::called_functions(&entry.condition.expression));
                }
            }
            for mode in &hybrid.form.modes {
                model_context_calls.extend(layer::called_functions(&mode.invariant.expression));
                for equation in &mode.equations {
                    model_context_calls.extend(layer::called_functions(&equation.rate.expression));
                }
                for transition in &mode.transitions {
                    model_context_calls
                        .extend(layer::called_functions(&transition.guard.expression));
                    model_context_calls
                        .extend(layer::called_functions(&transition.reset.expression));
                }
            }
        }
        for declaration in &declarations.probabilistic {
            match declaration {
                ProbabilisticDeclaration::Random(random) => {
                    for value in &random.support {
                        model_context_calls
                            .extend(layer::called_functions(&value.value.expression));
                    }
                }
                ProbabilisticDeclaration::Reward(reward) => {
                    model_context_calls
                        .extend(layer::called_functions(&reward.expression.expression));
                }
                ProbabilisticDeclaration::Claim(claim) => {
                    add_activation_model_calls(&claim.activation, &mut model_context_calls);
                    add_probabilistic_body_model_calls(&claim.body, &mut model_context_calls);
                }
                ProbabilisticDeclaration::Delay(_) | ProbabilisticDeclaration::Workload(_) => {}
            }
        }
        for hyper in &declarations.hyper_clauses {
            match hyper {
                HyperDeclaration::Behaviours(form) => {
                    if let Some(matched) = &form.match_block {
                        model_context_calls.extend(layer::called_functions(&matched.expression));
                    }
                    add_temporal_formula_model_calls(&form.body, &mut model_context_calls);
                }
                HyperDeclaration::Finite(form) => {
                    model_context_calls.extend(layer::called_functions(&form.body.expression));
                }
                HyperDeclaration::Relation(form) => {
                    model_context_calls.extend(layer::called_functions(&form.body.expression));
                }
            }
        }
        for refinement in &declarations.refinements {
            for row in &refinement.form.rows {
                match row {
                    fsl_forms::RefinementRowForm::Object(row) => {
                        for field in &row.fields {
                            model_context_calls
                                .extend(layer::called_functions(&field.value.expression));
                        }
                    }
                    fsl_forms::RefinementRowForm::History(row) => {
                        for update in &row.updates {
                            model_context_calls
                                .extend(layer::called_functions(&update.value.expression));
                        }
                    }
                    fsl_forms::RefinementRowForm::Population(_)
                    | fsl_forms::RefinementRowForm::Step(_)
                    | fsl_forms::RefinementRowForm::Fairness(_) => {}
                }
            }
        }
    }
    model_context_calls
}

/// By function index, whether its body is a model-family declaration or is
/// reached from a model context.
fn model_function_bodies(declarations: &PackageDeclarations) -> Vec<bool> {
    let mut model_context_calls = model_context_calls(declarations);
    let function_indices: std::collections::BTreeMap<_, _> = declarations
        .functions
        .iter()
        .enumerate()
        .map(|(index, function)| (function.name.as_str(), index))
        .collect();
    let mut model_function_bodies = vec![false; declarations.functions.len()];
    // Operation bodies and their synthesized precondition functions are
    // model-family declarations even when no ordinary named function
    // calls them. They can read model populations just like clauses
    // reached from a model-context function.
    for index in declarations.model_clauses.keys() {
        if let Some(model_function) = model_function_bodies.get_mut(*index) {
            *model_function = true;
        }
    }
    while let Some(name) = model_context_calls.pop() {
        let Some(index) = function_indices.get(name.as_str()).copied() else {
            continue;
        };
        if model_function_bodies[index] {
            continue;
        }
        model_function_bodies[index] = true;
        model_context_calls.extend(layer::called_functions(&declarations.functions[index].body));
    }
    model_function_bodies
}

/// Every declared signature, resolved, with the scope that carries their
/// bounds and the selected IEEE profile.
fn signatures(
    scope: Scope,
    declarations: &PackageDeclarations,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<(Scope, Signatures), Vec<SemanticCheckRefusal>> {
    if let Some(index) = declarations
        .resolved_signatures
        .first_out_of_range(declarations.functions.len())
    {
        return Err(vec![invalid_dispatch(
            root(Origin::Expression),
            InvalidDispatchDeclaration::ResolvedSignatureOutOfRange { index },
        )]);
    }
    let mut refusals = Vec::new();
    let mut signatures: Vec<Signature> = Vec::with_capacity(declarations.functions.len());
    for (index, function) in declarations.functions.iter().enumerate() {
        let location = body_location(index, &function.name);
        let resolved = match declarations.resolved_signatures.get(index) {
            // `check::checked_dispatch`'s synthesized clauses: already
            // resolved from a model signature, never rendered back into
            // syntax (see that module's own doc).
            Some((parameters, result)) => crate::check::declaration_copy::parameters(
                parameters,
                exact.bounds(),
                exact.storage(),
            )
            .and_then(|parameters| {
                Ok((
                    parameters,
                    result.checked_copy(exact.bounds(), exact.storage())?,
                ))
            })
            .map_err(|stop| vec![crate::check::stage_exec::stop_refusal(&location, &stop)]),
            None => resolve_signature(&scope, function, &location, exact),
        };
        match resolved {
            Ok((parameters, result)) => signatures.push(Signature {
                name: function.name.clone(),
                parameters,
                result,
                callable_by_name: function.callable_by_name(),
            }),
            Err(mut function_refusals) => refusals.append(&mut function_refusals),
        }
    }
    if !refusals.is_empty() {
        return Err(refusals);
    }
    let signature_bounds: BTreeMap<String, check::SignatureBounds> = declarations
        .functions
        .iter()
        .map(|function| {
            let bounds = check::SignatureBounds {
                parameters: function
                    .parameters
                    .iter()
                    .map(|(_, form)| scope.form_bounds(form))
                    .collect(),
                result: scope.form_bounds(&function.result),
            };
            (function.name.clone(), bounds)
        })
        .collect();
    let mut scope = scope.with_signature_bounds(signature_bounds);
    let has_ieee_literal = declarations.functions.iter().any(|function| {
        function.body.contains_ieee_literal()
            || function
                .measure
                .as_ref()
                .is_some_and(fsl_forms::Expression::contains_ieee_literal)
    }) || declarations
        .state_clauses
        .iter()
        .any(|clause| clause.body.contains_ieee_literal())
        || declarations
            .temporal_clauses
            .iter()
            .any(temporal_clause::TemporalDeclaration::has_ieee_literal)
        || declarations
            .hyper_clauses
            .iter()
            .any(hyper_clause::declaration_has_ieee_literal)
        || declarations.synthesis_forms.iter().any(|form| {
            form.objective
                .as_ref()
                .is_some_and(|objective| objective.expression.expression.contains_ieee_literal())
                || form.satisfies.expression.contains_ieee_literal()
        });
    scope
        .select_declared_ieee_profile(&signatures, has_ieee_literal)
        .map_err(|refusal| vec![refusal])?;
    let signatures = Signatures::new(signatures);
    Ok((scope, signatures))
}

/// Refuses duplicate dispatch operations, then every table entry that does
/// not match its operation.
fn dispatch_declarations(
    scope: &Scope,
    signatures: &Signatures,
    dispatch_tables: &[DispatchTable],
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let mut refusals = Vec::new();
    let mut seen_operations = std::collections::BTreeSet::new();
    for operation in &scope.dispatch_operations {
        if !seen_operations.insert((operation.receiver_type.clone(), operation.member.clone())) {
            refusals.push(invalid_dispatch(
                root(Origin::Expression),
                InvalidDispatchDeclaration::DuplicateOperation {
                    receiver_type: operation.receiver_type.clone(),
                    member: operation.member.clone(),
                },
            ));
        }
    }
    if !refusals.is_empty() {
        return Err(refusals);
    }
    for operation in &scope.dispatch_operations {
        let Some(table) = dispatch_tables.get(operation.table) else {
            refusals.push(invalid_dispatch(
                root(Origin::Expression),
                InvalidDispatchDeclaration::TableOutOfRange {
                    member: operation.member.clone(),
                    table: operation.table,
                },
            ));
            continue;
        };
        for (_, candidate) in table.entries() {
            if let Err(refusal) = validate_dispatch_function(
                signatures.as_slice(),
                candidate.body(),
                &operation.parameters,
                &operation.result,
                DispatchFunctionRole::Body,
            ) {
                refusals.push(refusal);
            }
            if let Some(precondition) = candidate.precondition() {
                if let Err(refusal) = validate_dispatch_function(
                    signatures.as_slice(),
                    precondition,
                    &operation.parameters,
                    &ValueType::Boolean,
                    DispatchFunctionRole::Precondition,
                ) {
                    refusals.push(refusal);
                }
            }
            for &clause in candidate.precondition_clauses() {
                if let Err(refusal) = validate_dispatch_function(
                    signatures.as_slice(),
                    clause,
                    &operation.parameters,
                    &ValueType::Boolean,
                    DispatchFunctionRole::PreconditionClause,
                ) {
                    refusals.push(refusal);
                }
            }
        }
    }
    if !refusals.is_empty() {
        return Err(refusals);
    }
    Ok(())
}

/// The spans later stages read, with those of the declarations that have no
/// span of their own in the type table.
fn spans(declarations: &mut PackageDeclarations) -> Spans {
    let mut type_spans = std::mem::take(&mut declarations.declared_type_spans);
    for (index, equivalence) in declarations.dimension_equivalences.iter().enumerate() {
        type_spans.insert(lowering::equivalence_origin(index), equivalence.span);
    }
    for refinement in &declarations.refinements {
        type_spans.insert(
            refinement_origin(&refinement.form.name.name),
            refinement.form.span,
        );
    }
    for (index, source) in declarations.time_sources.iter().enumerate() {
        type_spans.insert(time_source_origin(index), source.span);
        if let Some(span) = source.tick_operation_span {
            type_spans.insert(time_operation_origin(index), span);
        }
    }
    Spans {
        site_spans: std::mem::take(&mut declarations.declared_site_spans),
        type_spans,
    }
}

/// The selected extension definitions, in authority and identity order.
fn extensions(
    held: &crate::library::extension::HeldExtensions,
) -> (
    Vec<DefinitionRef>,
    crate::library::extension::SelectedDefinitions,
) {
    let mut held_extensions: Vec<_> = held.iter().collect();
    held_extensions.sort_by(|a, b| {
        let (a, b) = (a.definition(), b.definition());
        (a.authority(), a.identity()).cmp(&(b.authority(), b.identity()))
    });
    let extension_selections: Vec<_> = held_extensions
        .iter()
        .map(|held| held.definition().clone())
        .collect();
    let extension_definitions =
        crate::library::extension::SelectedDefinitions::of(held_extensions.iter().copied());
    (extension_selections, extension_definitions)
}

/// The tables read out of `models`.
fn model_tables(
    models: &[AdmittedModel],
    exact: super::super::exact_ops::Exact<'_>,
) -> Result<ModelTables, filament_exact::Stop> {
    let (model_objects, object_types) = model_object_tables(models, exact)?;
    let (model_owners, owner_types) = model_owner_tables(models, exact)?;
    let model_non_owners = model_non_owner_tables(models, exact)?;
    let model_names = abstraction::model_names(models, exact)?;
    let model_populations = model_population_tables(models, exact)?;
    let population_bounds = checked_population_bounds(models, exact)?;
    let population_keys = population_key_table(models);
    let mut protocol_population_types = BTreeMap::new();
    for population in models.iter().flat_map(AdmittedModel::named_populations) {
        let node = crate::model::key::population_node_key(
            population.key,
            exact.bounds(),
            exact.storage(),
        )?;
        protocol_population_types.insert(node, (population.key.clone(), population.members));
    }
    let declaration_keys = models
        .iter()
        .flat_map(AdmittedModel::record_keys)
        .cloned()
        .collect();
    let mut object_nodes = BTreeMap::new();
    for declaration in object_types.keys().chain(owner_types.keys()) {
        for model in models {
            if let Some(node) = model.model_node_key(declaration, exact)? {
                object_nodes.insert(declaration.clone(), node);
                break;
            }
        }
    }
    Ok(ModelTables {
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
    })
}

/// One selection and root per model identity; refuses two different packages
/// under one identity.
fn model_roots(
    models: &[AdmittedModel],
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<ModelRoots, Vec<SemanticCheckRefusal>> {
    // FR-094 (ADR-013 O-01): a selection is the identity alone, so aliases
    // that admit one package share its selection; two different admitted
    // packages under one identity refuse.
    let mut admitted_by_identity: BTreeMap<String, &AdmittedModel> = BTreeMap::new();
    let mut selections_by_identity = BTreeMap::new();
    for model in models {
        // The synthetic source package supplies checked object and
        // operation declarations; it is not a domain model selection.
        if model.alias() == Some("") {
            continue;
        }
        let selection = model.selection();
        if let Some(existing) = admitted_by_identity.get(&selection.identity) {
            if !existing.same_package(model) {
                return Err(vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::DuplicateModelSelection(selection.identity.clone()),
                    ))),
                }]);
            }
        } else {
            admitted_by_identity.insert(selection.identity.clone(), model);
            selections_by_identity.insert(selection.identity.clone(), selection.clone());
        }
    }
    let model_selections: Vec<_> = selections_by_identity.into_values().collect();
    // FR-094 (ADR-013 O-01): aliases that select one package version
    // share one model root; conflicting versions of one identity refuse.
    // FSpec FR-322 `model_root`: one key per selection, from the check's
    // identity limits, shared by the refinement headers and the emitter.
    let mut model_roots = Vec::with_capacity(model_selections.len());
    for selection in &model_selections {
        let key = model_root_key(selection, exact.bounds(), exact.storage()).map_err(|stop| {
            vec![crate::check::stage_exec::stop_refusal(
                &root(Origin::Expression),
                &stop,
            )]
        })?;
        model_roots.push(key);
    }
    let model_root_locations = model_selections
        .iter()
        .map(|selection| {
            let alias = admitted_by_identity
                .get(&selection.identity)
                .and_then(|model| model.alias())
                .unwrap_or(&selection.identity);
            Location::root(Origin::TypeDeclaration {
                name: alias.to_owned(),
            })
        })
        .collect();
    Ok(ModelRoots {
        model_selections,
        model_roots,
        model_root_locations,
    })
}

/// The object type of each `Population<T>[N]` parameter and result.
fn population_targets(
    scope: &Scope,
    functions: &[FunctionDeclaration],
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<PopulationTargets, Vec<SemanticCheckRefusal>> {
    let mut refusals = Vec::new();
    // FR-094: the object type `T` of each `Population<T>[N]` parameter,
    // from its resolved type form (the checked type carries only `N`).
    let mut population_targets: Vec<Vec<Option<EffectiveId>>> = Vec::with_capacity(functions.len());
    // The object type `T` of a `Population<T>[N]` result, likewise.
    let mut result_population_targets: Vec<Option<EffectiveId>> =
        Vec::with_capacity(functions.len());
    for (index, function) in functions.iter().enumerate() {
        let location = body_location(index, &function.name);
        let mut targets = Vec::with_capacity(function.parameters.len());
        for (_, form) in &function.parameters {
            match type_form::population_target(
                &scope.for_declaration(&function.name, exact),
                form,
                &location,
            ) {
                Ok(target) => targets.push(target),
                Err(refusal) => refusals.push(refusal),
            }
        }
        population_targets.push(targets);
        match type_form::population_target(
            &scope.for_declaration(&function.name, exact),
            &function.result,
            &location,
        ) {
            Ok(target) => result_population_targets.push(target),
            Err(refusal) => {
                refusals.push(refusal);
                result_population_targets.push(None);
            }
        }
    }
    if !refusals.is_empty() {
        return Err(refusals);
    }
    Ok((population_targets, result_population_targets))
}
