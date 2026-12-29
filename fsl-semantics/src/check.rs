// SPDX-License-Identifier: AGPL-3.0-or-later
//! Explicit facade for ADR-041 rank-3 `check` paths.

pub use fsl_semantics_check::check::admit_with_original_union_keys;
pub use fsl_semantics_check::check::synthesis_domain_converts;
pub use fsl_semantics_check::check::{
    admit_confidence, admit_integer_division, admit_integer_division_with, bare_always_holds,
    builtin_boolean_type_key, builtin_integer_type_key, builtin_rational_type_key,
    builtin_scalar_type_key, builtin_string_type_key, builtin_text_type_key,
    capability_applies_to_declaration, capability_family_label, capability_from_wire,
    capability_wire, check_member_values, checked_dispatch_operation, checked_protocol_node_id,
    checking_bounds, claim_application_location, claim_bounded_measure, claim_declaration_location,
    claim_domain_kinds, claim_exact_only, claim_exact_only_form, claim_interval_location,
    claim_over_location, claim_reads, claim_reads_clock, claim_requirements,
    claim_requirements_over, claim_reward_read, classify_package_hyper_facts,
    clock_field_member_type, clock_part_order, clock_predicate_operands, clock_reference_target,
    collection_kind, declaration_location, delay_node_key,
    derived_node_key, duration_window_model_nodes, duration_window_units, environment_bounds,
    field_defect, formula_member_path, fsl_population, granularity_spelling, has_existential_match,
    has_universal_match, history_row_order_key, history_value_type_is_bounded, hybrid_horizon,
    hyper_universals, hyper_unsupported_reason, identifier_defect, imported_source_location,
    integer_division_role, interval_key, invariant_site, is_clock_unit_node, kind_spelling,
    mint_union_member_key, model_operation_table, model_root_key, model_time_binding,
    named_populations, node_keys_within, node_predicates, object_type_supertypes, observation,
    operation_clause_origin, package_aggregate, package_alternative, package_atom_slot,
    package_claim, package_clause, package_clause_operation, package_clock_collection_shape,
    package_clocked_probabilistic_predicate, package_constraint, package_copy_generator,
    package_copy_group, package_duration_window, package_family_part, package_fraction_measure,
    package_guard, package_hyper_clause, package_invariant, package_model_time_clause,
    package_of_source_rows, package_part, package_predicate, package_predicate_node,
    package_probabilistic_model, package_probabilistic_predicate, package_protocol_fairness,
    package_reset, package_resets, package_run_clause, package_state_graph_claim,
    package_temporal_formula, path_defect, position_counting_operator,
    probabilistic_claim_requirements, probabilistic_declaration_location, protocol_site,
    push_timed_binding, push_timed_literal, push_timed_reference, quantity_spelling,
    random_parameter_node_key, reads_at_activation, relation_code_claim, resolve_integer_division,
    resolve_profiles, retain_model_population_domains, reward_node_key, schedule_claim_occurrence,
    schedule_claim_requirements, set_checking_bound, set_environment_bound, sort_clock_constraints,
    source_declarations_from_graph, source_declarations_from_graph_with_composites,
    source_declarations_from_graph_with_composites_located,
    source_identity, source_object_owner_chain, source_type_node_key, source_use_text_order,
    state_clause_named_reads, state_graph_predicate_site, state_graph_requirements,
    strongly_connected_components_bounded, structural_node_key,
    task_fixed_work, temporal_profile_definition, temporal_profile_from_identity,
    terminal_predicate_site, timed_by, timed_form_member_path, timed_interval_key,
    timed_node_ordinal, to_kernel_value_type, type_invariant_site, weighting_reward,
    workload_model_node_key, workload_node_key, write_protocol_site, written_of_pre_state,
    AbstractSide, AbstractStepClass, AbstractStepKind, AbstractionKey, AbstractionNodeRefusal,
    AbstractionNodes, AbstractionRefusal, AbstractionTerm, AdmittedImport, AdmittedModel,
    AggregateComparison, AggregateTerm, AliasKind, AlternativeEntry, AmbiguousMember,
    AmbiguousQualified, ApplicationTerm, ArithmeticOp, ArmFault, AssemblyCause, AssemblyError,
    AssemblyLimits, AssemblyRefusal, AssemblyRun, AssuranceProfile, AttemptDeclaration,
    AuthoredBinding, AuthoringDeclarationIdentity, AuthoringObservation, AuthoringQueryFailure,
    AuthoringQueryKind, AuthoringQueryOutput, Binding, BindingValue, BindingValueViews, BodyTerm,
    BoundedCompositionGraphRefusal, BuiltinScalar, CaptureIndex, ChannelEnd, CheckCause,
    CheckedAbstractionRelation, CheckedBinding, CheckedClauseKind, CheckedCompletion,
    CheckedComponent, CheckedComposition, CheckedDeclaration, CheckedDependencyKind,
    CheckedDependencyReference, CheckedDependencySite, CheckedFiniteHyperClause,
    CheckedFiniteTraceQuantifier, CheckedFrameBinding, CheckedFunctionRef, CheckedHybridClaim,
    CheckedHybridModel, CheckedHybridSynthesis, CheckedImplementationGuarantee, CheckedInduction,
    CheckedMode, CheckedOperationBody, CheckedOperationContractReferences,
    CheckedOperationPopulation, CheckedOperator, CheckedSynthesis, CheckedSynthesisClaim,
    CheckedTransition, CheckingLimitKind, CheckingStage, ClaimMemberPath, ClaimNormalForm,
    ClaimReadFault, ClaimReads, ClaimRef, ClaimSite, ClauseCheck, ClauseConstraint, ClauseEntry,
    ClauseRef, ClauseSite, ClockConstraintDraft, ClockConstraintOrder, ClockFieldDraft,
    ClockReadingDeclaration, ClockSelectionFault, ClockSite, ClockSlot, ClockStepOrder,
    ClockTypePosition, ClockUnitSelection, ClockUse, CompareOp, CompletionAnswer, ComponentEntry,
    ComponentGuaranteeKey, ComponentPackages, ComponentSubject, CompositionClauseFacts,
    CompositionCycle, CompositionGraphErrorCode, CompositionGraphRefusal, CompositionGuarantee,
    CompositionItem, CompositionName, CompositionPremise, CompositionRefusal, CompositionRule,
    CompositionSlot, CompositionSlotKey, CompositionSpans, CompositionSupply, CompositionTerm,
    ConfidenceFault, ConstraintEntry, ConstraintNodes, ConstraintTargetNodes, ContinuousVariable,
    Correspondence, DecimalLiteralLimits, DeclarationRegions, DeclaringForm, DelayFault,
    DimensionEquivalence, DispatchBridgeRefusal, DispatchFunctionRole, DispatchLinkCause,
    DispatchProducerDecision, DispatchRoot, DispatchSubtypeFailure, Edge, EndDeclaration,
    EnumBinding, EnvironmentEntry, EnvironmentMember, EqualityConversionEdgeIdentity,
    EqualityDimensionIdentity, EqualityDimensionRole, EqualityDimensionTermIdentity,
    EqualityOperandTypeFact, EqualityOperandTypeIdentity, EqualityProducerData,
    EqualityProducerIdentity, EqualityUnitIdentityFact, EqualityUnitOperandRole,
    EqualityUnitTypeFact, EquivalenceClasses, EquivalenceFault, EquivalenceRetained,
    ExcludedClauseForm, ExecutionPointRefusal, ExhaustivenessObligation, ExtensionCause,
    ExtensionClauseTerm, ExtensionTerm, ExtentClass, FairnessRead, ForeignView, FrameBinding,
    FrameDeclaredIn, FrameDeletesScoped, FrameEntry, FrameField, FrameModifies, FrameNodes,
    FrameScope, FrameTerm, FrameWrite, GroupMember, GroupTerm, GuaranteeClause,
    GuaranteeItemRefusal, GuaranteeName, GuaranteeRefusal, GuaranteeSlot, GuaranteeSpans,
    GuardEntry, GuardNodes, Hollow, HorizonOutOfRange, HybridActivation, HybridCapture,
    HybridCause, HybridClaimDeclaration, HybridClock, HybridDeclaration, HybridFairness,
    HybridFormula, HybridHorizon, HybridInterval, HybridModelIndex, HybridPlanGoal, HybridTerm,
    HybridTermHome, HybridTermNode, HyperBindingSlot, HyperCause, HyperDeclaration,
    HyperDeclarations, I128Limit, IdentityForm, IdentityNode, IdentityObserving,
    ImplementationGuaranteeTerm, InductionName, InductionRefusal, InitialEntry, IntegerOutsideI128,
    IntegerSite, IntervalSource, InvalidDispatchDeclaration, InvalidModelOwner, InvalidSourceOwner,
    InvalidSumVariants, InvariantEntry, InvariantNodes, ItemKind, ItemPlacement, JoinFault,
    KeyFault, KeyedCatalogClass, KeyedClassCatalog, KeyedFairnessRow, KeyedHistoryRow,
    KeyedMemoryClass, KeyedObjectRow, KeyedPopulationRow, KeyedRefinementRows, KeyedStepRow,
    KeyedStepTarget, LabelStep, LawRole, LeafSegment, LeafTerm, ListDefect, ListDefectKind,
    LiteralValue, LogicOp, MalformedEntry, MalformedMember, MalformedReason, MatchPart,
    MeasureEntry, MeasureObligation, MeasureValue, MemberCandidate, MemberTerm, MemberValues,
    MissingClauseField, ModeIndex, ModelClause, ModelConformanceFailure, ModelFamily,
    ModelGateRefusal, ModelOwner, ModelRecords, ModelTimeSource, NamedDeclaration, NavigationBound,
    NegotiationCause, NegotiationOutcome, NodeKeyRefusal, NodeRef, NodeTag, ObjectBinding,
    ObjectEntry, Obligation, ObligationCause, ObligationOwner, ObligationStage, ObservationReason,
    OperandText, Operation, OperationBodyDeclaration, OperationClauseDeclaration, OperationClauses,
    OperationContractClaim, OperationFrameFact, OperationLaw, OperationLeaf, OperationMode,
    OverBinding, Owner, OwnerKind, PackageAlignSkip, PackageClauseForm, PackageClauseRefusal,
    PackageDeclarations, PackageDelay, PackageDelayFamily, PackageEachActivation,
    PackageFairnessMember, PackageFormulaNode, PackageHyperForm, PackageHyperParameter,
    PackageHyperQuantifier, PackageLiteral, PackageMatchConjunct, PackageProbabilistic,
    PackageProbabilisticRefusal, PackageProbabilityClaimBody, PackageProbabilityClaimForm,
    PackagePropertyRefusal, PackageRandomParameter, PackageReward, PackageStateGraphForm,
    PackageStateGraphKind, PackageStatePredicate, PackageSupport, PackageWeight, PackageWorkload,
    PartEntry, PartNodes, PathConditionView, PathDefect, PathGuard, PendingLinks, PlaceRow,
    PlanParameterOrigin, PopulationBinding, PopulationEntry, PositionProfile, PreconditionSite,
    PredicateEntry, PremiseEntry, ProbabilisticCause, ProbabilisticDeclaration,
    ProbabilisticFeature, ProfileCause, ProfileRefusal, ProgressEntry, ProgressMeasure,
    ProgressMember, ProtocolAnchorCause, ProtocolCheckRefusal, ProtocolClauseFamily,
    ProtocolConstruct, ProtocolReferenceCause, ProtocolSite, ProvedInterval, QualifiedCandidate,
    QualitativeForm, QuantifierKind, ReadClass, ReadClause, ReadComponent, ReadComposition,
    ReadEnvironment, ReadGuarantee, ReadGuaranteeMember, ReadPremise, ReadProgress, ReadSupply,
    RefinementCatalogClass, RefinementCatalogNode, RefinementCause, RefinementClassCatalog,
    RefinementDeclaration, RefinementFairness, RefinementFairnessOrigin, RefinementObligation,
    RefinementRefusal, RefinementStepSource, RefinementSupport, RefinementThreadTarget,
    RefusedProtocolDependency, RelatedEnd, RelatedSide, RelationshipDeclaration, Relationships,
    RequirementMap, RequirementRecord, ReservedSlotName, ResetConstraint, ResetEntry, ResetNodes,
    ResetTargetNodes, ResetsEntry, ResolvedDeclarationType, ResolvedSignatures, ResultBound,
    RetainedCheckRefusal, RowClass, RowObservation, RustField, RustIdentifier, RustMember,
    RustMemberName, RustParameter, RustPath, RustReceiver, SchedulerRead, Scope,
    SelectedModelUnion, SelectedModelUnionCase, SelectedModelUnionPayload, SemanticCheckRefusal,
    SemanticGraph, SemanticNode, ShadowedDeclaration, SiteGuard, SitePathConditionView,
    SlotBacking, SlotKey, SlotKind, SlotMaximum, SlotRole, SlotTag, SourceCheckedGraph,
    SourceClockEntry, SourceClockMembers, SourceCollection, SourceEnumDeclaration,
    ContextSourcePreparedCheckRefusal, SourceEnumMember, SourceObjectFault, SourceOwner,
    SourcePreparation,
    SourcePreparedCheckRefusal, SourceRefinement, SourceRowField, SourceRowObject,
    SourceRowOperation, SourceRowParameter, SourceRowPopulation, SourceUseBudget,
    SourceUseIdentity, SourceUseKeyOrder, SourceUseLocation, SourceUseLocations, SourceUseLocus,
    SourceUseRefusal, SourceUseRefusalCode, SourceUseRoot, SourceUseRoots, StageLimitCause,
    StateClauseDeclaration, StateGraphCause, StateGraphDeclaration, StateModelAssembly,
    StateModelRefusal, StateObjectTypesFailure, Statement, StepLabel, StepReadTerm,
    StepSimulationEntry, SubjectOperation, SumCaseCause, Supplies, SuppliesEntry, SupplyEntry,
    TaskSetDeclaration, TaskSetDefect, TaskTimeMember, TemporalCause, TemporalDeclaration,
    TemporalDeclarations, TemporalSelection, TemporalTraceFamily, TerminalClauseDeclaration,
    TerminalClauseKind, TerminalMode, TerminalNode, TerminalRefusal, TimeNominalForm,
    TimeNominalNode, TimeNominalOrigin, TimeTypeMismatchReason, TimeUnitCause, TimedClauseNodes,
    TimedConstruct, TimedDeclaration, TimedModelDraft, TimedOmission, TimedSite, TopologyFault,
    TopologyRetained, TransitionIndex, TupleMember, TupleTerm, TypeFormFault,
    TypeInvariantDeclaration, TypeInvariantRefusal, UnknownCapabilityLabel, UnsupportedFeature,
    UnwrittenTimedMember, ValueClaim, ValueDeclarations, ValueFunctionFamily, ValueView,
    ValueViewEntry, ValueViewMember, VariableClass, VariableIndex, VariantCaseDeclaration,
    VariantTypeDeclaration, WeightOwner, ALL_CAPABILITIES, DEFAULT_CLOCK_ROLE,
    DEFAULT_DECIMAL_SCALE, GUARANTEE_POWERSET_COMPOSITION_PROFILE,
};
pub use fsl_semantics_check::check::{admit_package_plan, PackagePlanAdmissionFailure};
#[cfg(feature = "test-support")]
pub use fsl_semantics_check::check::{
    admitted_source, check_clauses, check_hyper_clauses, checked_dispatch_selected_operation,
    declaration, empty_scope, fixture_source, json_depth, model_type_environment,
    received_kernel_causes, root_location, scope_with, CheckedHyper,
};

/// The nested expression forms of TC-415 step 10 (FR-093-AC-14), as
/// declarations a test builds at any depth: `f` with a form nested `levels`
/// times, beside the functions, types and alias it calls. The semantic check
/// tests and the package emitter tests (FR-264-AC-2) both build their deep
/// packages from here, so there is one list of forms.
#[cfg(feature = "test-support")]
pub mod depth_forms {
    pub use fsl_semantics_check::check::depth_forms::{
        binary, boolean, declarations, function, int_form, integer_expr, name_expr, sequence_of,
        types, Form, FORMS,
    };
}
pub use crate::value::node_path;

/// The oracle for FSpec's five-stratum body grammar (FR-322 "Body grammar"):
/// whether a JSON node body, or a node-identity preimage's body, is drawn
/// from it. FSpec owns the grammar; this module only checks a written body
/// against it, so a test can walk every body of a checked package.
#[cfg(feature = "test-support")]
pub mod stratum {
    pub use fsl_semantics_check::check::stratum::is_stratified_body;
}

/// Test-only helpers for S3 check fixtures.
#[cfg(feature = "test-support")]
pub mod test_support {
    pub use fsl_semantics_check::check::test_support::{
        check_context, declaration_signature, declarations_for, limits, ImportedNames, Signature,
        Signatures, StageLimits, TestExec, ZeroRewardEvaluator,
    };
}

/// Sealed union declarations for evaluator and replay tests (FR-321, FR-322).
#[cfg(feature = "test-support")]
pub mod union_fixture {
    pub use fsl_semantics_check::check::union_fixture::{
        handle, member, settled, tree, types, union_type, value,
    };
}

pub use fsl_semantics_check::check::{package_of_source_rows_with_funding, SourceRowFunding};
