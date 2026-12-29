// SPDX-License-Identifier: AGPL-3.0-or-later
//! Explicit facade for ADR-041 rank-1 domain model paths.

pub use fsl_semantics_model::model::StopRecord;

/// Model-normalization limits and named limit stops.
pub mod accounting {
    pub use fsl_semantics_model::model::accounting::{
        ModelNormalizationLimits, NormalizationLimitKind, NormalizationStage, NormalizationSteps,
        NormalizationVisitFailure,
    };
    pub use fsl_semantics_model::model::StopRecord;
}
/// Admitted domain-package declarations indexed for native model linking.
pub mod admitted {
    pub use fsl_semantics_model::model::admitted::{
        AdmitFailure, AdmittedModelPackage, Declaration, DeclarationKind,
    };
}
/// Temporal interval and clock facts carried between package readers.
pub mod carried {
    pub use fsl_semantics_model::model::carried::{CarriedIntervalSource, ClockFact};
}
/// Clock-place identity encoding and declared-place checks shared by admission and evaluation.
pub mod clock_reference {
    pub use fsl_semantics_model::model::clock_reference::{
        clock_reference_target, clock_reference_type, encode_identity, encode_identity_text_with,
        has_valid_selectors, is_clock_type, is_declared_identity, is_declared_owner_scope,
        is_declared_template, reference_type, DeclaredClockPlaces, PlaceRow,
    };
    /// Structured clock-place identities, collection carriers and path selectors.
    pub mod identity {
        pub use fsl_semantics_model::model::clock_reference::identity::{
            Carrier, CarrierLayer, CarrierLeaf, CollectionKind, CollectionShape, Decimal,
            DeclarationScope, IdentityError, PathEntry, PlaceIdentity, PlaceTemplate,
            PopulationProjectionError, SlotIndex,
        };
    }
    /// Clock declarations resolved in their original source or admitted-package scope.
    pub mod normalization {
        pub use fsl_semantics_model::model::clock_reference::normalization::{
            ClockDeclarationAmbiguity, ClockDeclarationCollision, ClockDeclarationOrigin,
            ClockDeclarationResolutionError, ClockDeclarationTable, ClockRunPlace,
            OriginalClockMemberOrigin, SourceDeclarationFact, SourceDeclarations,
        };
    }
    /// Normalization of checked clock paths against their declaration context.
    pub mod path {
        pub use fsl_semantics_model::model::clock_reference::path::normalize;
    }
}
/// Field and operation redefinition, subsetting and conformance-axis checks.
pub mod conformance {
    pub use fsl_semantics_model::model::conformance::{
        charge_refinement_axis, check_field_redefinition, check_operation_redefinition,
        check_subsetting, resolve_redefinition_target, AxisFailure, ConformanceCheckOutcome,
        ConformanceOutcome, RedefinitionTargetOutcome,
    };
}
/// Link-time method-family applicability, dominance and dispatch tables.
pub mod dispatch {
    pub use fsl_semantics_model::model::dispatch::{
        link_dispatch, link_dispatch_counted, DispatchLinkOutcome, DispatchTable, DominancePair,
        FamilySteps, GeneralizationClosure, LinkCheckOutcome, SubtypeRefusal, UnclosedMethodSet,
    };
}
/// Domain-package declaration records and value-type references consumed by normalization.
pub mod domain_package {
    pub use fsl_semantics_model::model::domain_package::{
        tuple_data_projection, unaliased, AliasTypeRecord, AllocationRecord, ClauseRecord,
        ComponentRecord, DeclaredSlot, DomainPackage, DomainPackageRecord, EndpointRecord,
        EnumRecord, EventTypeRecord, Extent, FieldMemberRecord, MapTypeRecord, Multiplicity,
        NamespaceRecord, NamespaceTerm, NativeValueType, ObjectTypeRecord, OperationContractClause,
        OperationMemberRecord, OperationParameterRecord, OperationResult, OptionTypeRecord,
        OriginalDeclaration, PackageDimensionRecord, PackageUnitRecord, ParsedOperationClause,
        ParsedTypeInvariant, PersistenceInterfaceRecord, PopulationRecord, PortDirection,
        ProcessRecord, ProcessStepKind, ProcessStepRecord, RecordValueTypeRecord,
        RelationshipDirection, RelationshipEnd, RelationshipRecord, ScalarTypeRecord,
        ScalarValueDomain, SequenceTypeRecord, StateMachineRecord, StateMachineStateRecord,
        StateMachineTransitionRecord, TuplePositionRecord, TupleValueTypeRecord, ValueBoundRecord,
        ValueTypeRef, VariantRecord, DOMAIN_PACKAGE_PROFILE,
    };
}
/// Effective state-machine states and transitions read from a completed model view.
pub mod effective_state_machine {
    pub use fsl_semantics_model::model::effective_state_machine::{
        EffectiveState, EffectiveStateMachine, EffectiveTransition,
    };
}
/// Symbolic operation read, write and enabling locations derived from checked clauses.
pub mod footprint {
    pub use fsl_semantics_model::model::footprint::{
        admit_location_match_with_work, atom_form, derive_atom_reads, derive_atom_reads_over,
        derive_attempt_footprint_fallback,
        derive_attempt_footprint_fallback_with_reference_literals, derive_constraint_reads,
        derive_constraint_reads_over, derive_footprint,
        derive_footprint_over_selecting_with_budget, derive_footprint_selecting_with_budget,
        derive_from, derive_guard_reads, derive_guard_reads_over, derive_node_reads,
        derive_node_reads_over, derive_node_reads_over_with_budget, derive_selected_footprint,
        derive_selected_footprint_over, derive_selected_footprint_over_with_budget,
        derive_selected_footprint_with_budget, derive_selected_footprint_with_reference_literals,
        derive_slot_reads, derive_slot_reads_over, location_equal_with_work, observed_reads,
        parameter_target, pre_observed_locations, pre_observed_locations_with_budget,
        reference_literals_of, reference_literals_of_with_budget, AtomForm, AtomNode, ClauseBody,
        ClauseParameters, FootprintAdmission, FootprintDerivationError, FootprintGraph,
        FootprintObject, FootprintRefusal, GraphFootprint, Operation, PackageOperation,
        PreReadLocations, ReadNode, ReferenceLiterals, SymbolicFootprint, SymbolicLocation,
    };
}
/// Shared declaration index over an owned domain package.
pub mod index {
    pub use fsl_semantics_model::model::index::ModelIndex;
}
/// Semantic-IR model admission and reading of selected documents into domain-package records.
pub mod intake {
    pub use fsl_semantics_model::model::intake::{
        admit, admit_selections, admit_unit, admit_units, is_native_budget_denial,
        is_source_identity_uri, member_identity_name, native_budget_setting,
        number_lexeme_inexactness, parse_neutral_document, read_domain_package, read_records,
        read_value_type, selected_exact_declaration_row_matches_node,
        selected_exact_field_row_matches_node, selected_exact_identities_from_rows,
        type_identity_segment, variant_case_identity, DuplicatePackageIdentity,
        ModelPackageDocument, ModelPackageInput, NormalizedModel, OperationClauseFailure,
        ReadFailure, SelectedExactRows, SelectedModel, SelectedModels, SelectedModelsParts,
        TypeInvariantFailure, UnitIntakeCause, UnitIntakeRefusal,
    };
    /// Construct-meaning identities used to classify admitted model records.
    pub mod meaning {
        pub use fsl_semantics_model::model::intake::meaning::{
            ALL, EVENT_TYPE, NAMESPACE, OBJECT_TYPE, PERSISTENCE_INTERFACE, POPULATION, PROCESS,
            RECORD_VALUE_TYPE, STATE_MACHINE, SYSTEMS_ALLOCATION, SYSTEMS_CONNECTION,
            SYSTEMS_INTERFACE, SYSTEMS_PART, SYSTEMS_PORT, TUPLE_VALUE_TYPE, VALUE_TYPE,
            VARIANT_TYPE,
        };
    }
    /// Reserved native value-type prefix and pseudo-package identity used at model intake.
    pub mod native {
        pub use fsl_semantics_model::model::intake::native::{PREFIX, RESERVED_IDENTITY};
    }
}
/// Producer declaration keys and structural identities of effective model declarations.
pub mod key {
    #[cfg(feature = "test-support")]
    pub use fsl_semantics_model::model::key::DerivationDefect;
    pub use fsl_semantics_model::model::key::{
        declaration_equal_with_work, declaration_identity_text, declaring_node_key,
        effective_id_of, hex, model_declaration_key, model_node_key, node_key_refusal,
        object_type_node_key, population_node_identity, population_node_key, record_form,
        record_node_key, universe_identity_refusal, EffectiveDeclarationPreimage, EffectiveId,
        Fact, ModelNodeIdentity, PopulationKey, RuleRef, RULES_IDENTITY, RULE_INHERIT,
        RULE_QUALIFY, RULE_REDEFINE, RULE_SUBSET,
    };
}
/// Validation and deterministic expansion of an effective view's retained parent links.
pub mod links {
    pub use fsl_semantics_model::model::links::{ExpandError, Links, PathFact};
}
/// Source-value encodings of closed-population all-instances and lookup queries.
pub mod model_query {
    pub use fsl_semantics_model::model::model_query::{
        evaluate_all_instances, evaluate_lookup, ModelQueryHalt,
    };
}
/// Domain-package qualification, inheritance, redefinition and canonical effective views.
pub mod normalize {
    pub use fsl_semantics_model::model::normalize::{
        normalize, normalize_on, normalize_shared, normalize_with_steps, EffectiveParameterType,
        EffectiveView, EmptyRefusals, IntakeLimit, MemberPath, MemberRoot, ModelRefusal,
        ModelRefusalCause, NormalizeOutcome, ObjectUniverse, OfferedSelection, OwnedMemberPath,
        Refusals, UniverseIdentityError, ViewEntry, ViewOrderFailure, ViewPopulation,
    };
}
/// Admitted object/population environments and retained reference-origin observations.
pub mod object_environment {
    pub use fsl_semantics_model::model::object_environment::{
        visit_reference_origin_writes, ClockSizeObservation, ClockSizeShape, ClockSlotKey,
        ClockSlotObservation, ContextOriginIndex, FieldOriginIndex, ObjectEnvironment,
        ObservedRead, PlacePresences, PopulationConflict, PopulationProvenance, ReadLog,
        ReferenceOccurrence, ReferenceOriginBuilder, ReferenceOriginComparison,
        ReferenceOriginIndexStorageSink, ReferenceOriginIndices, ReferenceOriginLocus,
        ReferenceOriginPrefix, ReferenceOriginProjectionError, ReferenceOriginStorageSink,
        ReferenceOriginWrites, ReferenceOrigins, StepPosition, UnavailableReferenceOrigin,
    };
}
/// Admission of state snapshots, invocations and their model-bound observation records.
pub mod observation {
    pub use fsl_semantics_model::model::observation::ClockSnapshotShape;
    pub use fsl_semantics_model::model::observation::{
        admit_current_snapshot, admit_current_snapshot_with_provenance,
        admit_current_snapshot_with_views, admit_frame_invocation, admit_native_snapshot,
        admit_object_environment, admit_observations, admit_prepared_frame_invocation,
        admit_prepared_snapshot, admit_protocol_reference_seeds, admit_record_sample,
        admit_trace_snapshot, admit_trace_snapshot_bytes, admit_value_invariant_selection,
        admit_value_invariants_snapshot, admitted_population_document, allocation_failed_record,
        check_function_source_observation, collection_kind_of_tag, collection_tag,
        composite_bounds, declared_type_universe_for, document_format, document_reference,
        function_source_pre_reference, normalization_limit_record, observation_admission,
        population_universe_for, unit_id_named, unit_name_of, write_environment_candidate,
        write_environment_document, AdmissionFailure, AdmissionRecord, AdmissionUsage,
        AdmittedInvocation, AdmittedObservations, AdmittedValueOrigins, AnchorKind,
        BorrowedFrameFacts, BundleKey, BundlePart, BundleRefusal, ClauseFacts, ClauseSelection,
        ClauseSelectionInput, ContextSide, DocumentProvision, DocumentRef,
        DocumentRelationshipExtent, DocumentRelationshipLink, EnvironmentDocument,
        EnvironmentLabels, EnvironmentModel, EnvironmentObject, EnvironmentPopulation,
        EnvironmentRelationship, EnvironmentRelationshipEnd, EnvironmentRelationshipInstance,
        FrameChange, FrameFacts, FrameVerdict, FrameWitness, Keyed, LinkDifference, ModelFacts,
        ModelSelections, ModelView, ModelViewData, NativeFieldReference, NativeKind,
        NativeSnapshotCandidate, NativeSnapshotField, NativeSnapshotObject,
        NativeSnapshotPopulation, Observation, ObservationForm, ObservationLimits,
        ObservationOrigin, ObservationPreparationError, ObservationRole,
        OperationContractObservations, OperationFacts, OutOfRange, PathStep,
        PopulationEnumerationFailure, PopulationManifest, PostStateRange, Provisions, RawForm,
        RawItems, RawNative, RawNativeKind, RawRecord, RawTuple, RawValue, RawVariant,
        RecordFailure, RelationshipExtents, ResolveBundle, SelectedAnchor, SelectedObject,
        SelfKind, SnapshotValue, ValueEncoder, ValueInvariantObservations,
    };
    #[cfg(any(test, feature = "test-support"))]
    pub use fsl_semantics_model::model::observation::{
        admit_leaf_for_test, model_views_for_test, ObservationFixtureRefusal, RawObject,
        RawPopulation, RawTypeIdentity, References,
    };
    /// Observation-document admission helpers and unit-name/identity lookups.
    pub mod document {
        #[cfg(any(test, feature = "test-support"))]
        pub use fsl_semantics_model::model::observation::document::{
            admit_leaf_for_test, admit_parameters_for_test, ObservationFixtureRefusal,
        };
        pub use fsl_semantics_model::model::observation::document::{
            admit_record_sample, unit_id_named, unit_name_of, ObservationRole,
        };
    }
}
/// Authored operation-member paths and operation text from checked model records.
pub mod operation {
    pub use fsl_semantics_model::model::operation::{
        operation_clause_member, operation_clause_member_fields, operation_text,
    };
}
/// Raw JSON values whose authored shape is retained through semantic-IR intake.
pub mod origin {
    pub use fsl_semantics_model::model::origin::JsonValue;
}
/// Explicit population admission, typed-reference queries and invocation/frame decisions.
pub mod population {
    pub use fsl_semantics_model::model::population::{
        admit_binding, admit_binding_bounded, admit_invocation, admit_invocation_bound,
        all_instances, decide_frame, lookup, AdmissionLimitKind, AdmissionOutcome, AdmissionStage,
        AdmissionSteps, AllInstancesOutcome, BoundedAdmissionOutcome, FrameDecision, FrameDelta,
        FrameObject, FrameStop, FrameVisit, InvocationBinding, InvocationContext, InvocationDelta,
        LookupKey, LookupOutcome, MemberFieldValues, PopulationAdmissionLimits, PopulationBinding,
        PopulationDocument, PopulationId, PopulationMember, ReferenceKey, ReferenceSet,
        SubtypeClosureIncomplete, TypedReference,
    };
    pub use fsl_semantics_model::model::StopRecord;
}
/// Resolution of aliased systems-model names against admitted effective declarations.
pub mod qualified {
    pub use fsl_semantics_model::model::qualified::{
        resolve_systems, ModelAlias, ResolveFailure, ResolvedSystemsElement,
    };
}
/// Model admission and normalization refusal causes with their member and signature locations.
pub mod refusal {
    pub use fsl_semantics_model::model::refusal::{
        EffectiveParameterType, Inexact, IntakeLimit, MemberPath, MemberRoot, MemberSegment,
        ModelRefusalCause, OfferedSelection, OwnedMemberPath, ParseMemberPathError, SignatureSite,
    };
    /// Exhaustive model-refusal samples for tests and enabled test-support consumers.
    #[cfg(any(test, feature = "test-support"))]
    pub mod fixtures {
        pub use fsl_semantics_model::model::refusal::fixtures::exhaustive_samples;
    }
}
/// Reward-expression evaluation port used by the semantic checker.
pub mod reward {
    pub use fsl_semantics_model::model::reward::{RewardEvaluationFailure, RewardEvaluator};
}
/// Source names and bounded spellings retained independently of checked identities.
pub mod spelling {
    pub use fsl_semantics_model::model::spelling::{
        bounded_quantity_spelling, fsl_spelling, resolved_fsl_spelling, unit_spelling_by,
        AliasNode, AliasTree, MemberSlot, SourceSpellings, TypeView,
    };
}
/// Retained model views, state storage and snapshot admission for checked state-family execution.
pub mod state {
    pub use fsl_semantics_model::model::state::{
        population_covers, selected_declaration_tables, visit_state_objects_storage,
        CompositeBounds, MemberBound, ModelDeclarationTable, ModelState, RetainedModelFailure,
        StateField, StateModel, StateModelMembers, StateMutationAdmission, StateObject,
        StateObjects, StatePopulation, StateStorageSink, StateTypes,
    };
}
/// Systems-element kind mapping and connection/allocation admission checks.
pub mod systems {
    pub use fsl_semantics_model::model::systems::{
        check_allocation, check_connection, classify, resolve_kind, AllocationCheckOutcome,
        ConditionFailure, ConnectionCheckOutcome, ConnectionOutcome, Kind, ResolvedElement,
        SystemsClassification,
    };
}
/// Classification of type-level clauses by their admitted semantic role.
pub mod type_invariant {
    pub use fsl_semantics_model::model::type_invariant::{ClauseRole, TypeClauseRoles};
}
/// Borrowed traversal of an effective view's declarations and members.
pub mod view_declarations {
    pub use fsl_semantics_model::model::view_declarations::{
        DeclarationIter, DeclarationRef, Declarations, FactRef, MemberIter,
    };
}

/// Domain-package selection constructors for tests and enabled test-support consumers.
#[cfg(any(test, feature = "test-support"))]
pub mod domain_package_fixture {
    pub use fsl_semantics_model::model::domain_package_fixture::DomainPackageRefFixture;
}
