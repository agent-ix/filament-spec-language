// SPDX-License-Identifier: AGPL-3.0-or-later
//! Explicit facade for ADR-041 rank-1 domain model paths.

pub mod accounting {
    pub use fsl_semantics_model::model::accounting::{
        ModelNormalizationLimits, NormalizationChargePoint, NormalizationIncomplete,
        NormalizationLimitKind, NormalizationMeter, MODEL_NORMALIZATION_OWNER,
    };
}
pub mod admitted {
    pub use fsl_semantics_model::model::admitted::{
        AdmitFailure, AdmittedModelPackage, Declaration, DeclarationKind,
    };
}
pub mod carried {
    pub use fsl_semantics_model::model::carried::{CarriedIntervalSource, ClockFact};
}
pub mod clock_reference {
    pub use fsl_semantics_model::model::clock_reference::{
        clock_reference_target, clock_reference_type, encode_identity, encode_identity_text_with,
        has_valid_selectors, is_clock_type, is_clock_type_with, is_declared_identity,
        is_declared_owner_scope, is_declared_template, reference_type, DeclaredClockPlaces,
        PlaceRow,
    };
    pub mod identity {
        pub use fsl_semantics_model::model::clock_reference::identity::{
            Carrier, CarrierLayer, CarrierLeaf, CollectionKind, CollectionShape, Decimal,
            DeclarationScope, IdentityError, PathEntry, PlaceIdentity, PlaceTemplate,
            PopulationProjectionError, SlotIndex,
        };
    }
    pub mod normalization {
        pub use fsl_semantics_model::model::clock_reference::normalization::{
            ClockDeclarationAmbiguity, ClockDeclarationCollision, ClockDeclarationOrigin,
            ClockDeclarationResolutionError, ClockDeclarationTable, ClockRunPlace,
            OriginalClockMemberOrigin, SourceDeclarationFact, SourceDeclarations,
        };
    }
    pub mod path {
        pub use fsl_semantics_model::model::clock_reference::path::normalize;
    }
    #[cfg(any(test, feature = "test-support"))]
    pub use fsl_semantics_model::model::clock_reference::is_declared_owner_scope_with_budget;
}
pub mod conformance {
    pub use fsl_semantics_model::model::conformance::{
        charge_refinement_axis, check_field_redefinition, check_operation_redefinition,
        check_subsetting, resolve_redefinition_target, AxisFailure, ConformanceCheckOutcome,
        ConformanceOutcome, RedefinitionTargetOutcome,
    };
}
pub mod dispatch {
    pub use fsl_semantics_model::model::dispatch::{
        link_dispatch, link_dispatch_counted, DispatchLinkOutcome, DispatchTable, DominancePair,
        FamilySteps, GeneralizationClosure, LinkCheckOutcome, SubtypeRefusal, UnclosedMethodSet,
    };
}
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
pub mod effective_state_machine {
    pub use fsl_semantics_model::model::effective_state_machine::{
        EffectiveState, EffectiveStateMachine, EffectiveTransition,
    };
}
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
        ClauseParameters, FootprintAdmission, FootprintBudget, FootprintDerivationError,
        FootprintGraph, FootprintObject, FootprintRefusal, GraphFootprint, Operation,
        PackageOperation, PreReadLocations, ReadNode, ReferenceLiterals, SymbolicFootprint,
        SymbolicLocation,
    };
}
pub mod index {
    pub use fsl_semantics_model::model::index::ModelIndex;
}
pub mod intake {
    pub use fsl_semantics_model::model::intake::{
        admit, admit_selections, admit_unit, admit_unit_with_cancel, admit_units_with_cancel,
        is_native_budget_denial, is_source_identity_uri, member_identity_name,
        native_budget_setting, number_lexeme_inexactness, parse_neutral_document,
        read_domain_package, read_records, read_value_type,
        selected_exact_declaration_row_matches_node, selected_exact_field_row_matches_node,
        selected_exact_identities_from_rows, type_identity_segment, variant_case_identity,
        DuplicatePackageIdentity, ModelPackageDocument, ModelPackageInput, NormalizedModel,
        OperationClauseFailure, SelectedExactRows, SelectedModel, SelectedModels,
        SelectedModelsParts, TypeInvariantFailure, UnitIntakeCause, UnitIntakeRefusal,
    };
    pub mod meaning {
        pub use fsl_semantics_model::model::intake::meaning::{
            ALL, EVENT_TYPE, NAMESPACE, OBJECT_TYPE, PERSISTENCE_INTERFACE, POPULATION, PROCESS,
            RECORD_VALUE_TYPE, STATE_MACHINE, SYSTEMS_ALLOCATION, SYSTEMS_CONNECTION,
            SYSTEMS_INTERFACE, SYSTEMS_PART, SYSTEMS_PORT, TUPLE_VALUE_TYPE, VALUE_TYPE,
            VARIANT_TYPE,
        };
    }
    pub mod native {
        pub use fsl_semantics_model::model::intake::native::{PREFIX, RESERVED_IDENTITY};
    }
}
pub mod key {
    pub use fsl_semantics_model::model::key::{
        declaration_equal_with_work, declaration_identity_text, declaring_node_key,
        effective_id_of, hex, model_declaration_key, model_node_key, node_key_refusal,
        object_type_node_key, population_node_identity, population_node_key, record_form,
        record_node_key, universe_identity_refusal, EffectiveDeclarationPreimage, EffectiveId,
        Fact, ModelNodeIdentity, PopulationKey, RuleRef, RULES_IDENTITY, RULE_INHERIT,
        RULE_QUALIFY, RULE_REDEFINE, RULE_SUBSET,
    };
    #[cfg(feature = "test-support")]
    pub use fsl_semantics_model::model::key::DerivationDefect;
}
pub mod links {
    pub use fsl_semantics_model::model::links::{ExpandError, Links, PathFact};
}
pub mod model_query {
    pub use fsl_semantics_model::model::model_query::{
        evaluate_all_instances, evaluate_lookup, ModelQueryHalt,
    };
}
pub mod normalize {
    pub use fsl_semantics_model::model::normalize::{
        normalize, normalize_on, normalize_shared, normalize_with_cancel, normalize_with_meter,
        EffectiveParameterType, EffectiveView, EmptyRefusals, IntakeLimit, MemberPath, MemberRoot,
        ModelRefusal, ModelRefusalCause, NormalizeOutcome, ObjectUniverse, OfferedSelection,
        OwnedMemberPath, Refusals, UniverseIdentityError, ViewEntry, ViewPopulation,
    };
}
pub mod object_environment {
    pub use fsl_semantics_model::model::object_environment::{
        visit_reference_origin_writes, ContextOriginIndex, FieldOriginIndex, ObjectEnvironment,
        ObservedRead, PlacePresences, PopulationConflict, PopulationProvenance, ReadLog,
        ReferenceOccurrence, ReferenceOriginBuilder, ReferenceOriginComparison,
        ReferenceOriginIndexStorageSink, ReferenceOriginIndices, ReferenceOriginLocus,
        ReferenceOriginPrefix, ReferenceOriginProjectionError, ReferenceOriginStorageSink,
        ReferenceOriginWrites, ReferenceOrigins, StepPosition, UnavailableReferenceOrigin,
    };
}
pub mod observation {
    pub use fsl_semantics_model::model::observation::{
        admit_current_snapshot, admit_current_snapshot_with_provenance,
        admit_current_snapshot_with_views, admit_frame_invocation, admit_object_environment,
        admit_observations, admit_protocol_reference_seeds, admit_record_sample,
        admit_trace_snapshot, admit_value_invariant_selection, admit_value_invariants_snapshot,
        admitted_population_document, allocation_failed_record, check_function_source_observation,
        collection_kind_of_tag, collection_tag, composite_bounds, copy_preparation_text,
        declared_type_universe_for, document_format, document_reference,
        function_source_pre_reference, normalization_limit_record, observation_admission,
        population_universe_for, unit_id_named, unit_name_of, write_environment_document,
        AdmissionFailure, AdmissionRecord, AdmissionUsage, AdmittedInvocation,
        AdmittedObservations, AdmittedValueOrigins, AnchorKind, BundleKey, BundlePart,
        BundleRefusal, ClauseFacts, ClauseSelection, ClauseSelectionInput, ContextSide,
        DocumentProvision, DocumentRef, EnvironmentLabels, EnvironmentModel, EnvironmentObject,
        EnvironmentPopulation, FrameChange, FrameFacts, FrameVerdict, FrameWitness, Keyed,
        LinkDifference, ModelFacts, ModelSelections, ModelView, ModelViewData, NativeKind,
        Observation, ObservationForm, ObservationLimits, ObservationOrigin,
        ObservationPreparationError, ObservationRole, OperationContractObservations,
        OperationFacts, OutOfRange, PathStep, PopulationEnumerationFailure, PopulationManifest,
        PostStateRange, Provisions, RawForm, RawItems, RawNative, RawNativeKind, RawRecord,
        RawTuple, RawValue, RawVariant, RelationshipExtents, ResolveBundle, SelectedAnchor,
        SelectedObject, SelfKind, SnapshotValue, ValueEncoder, ValueInvariantObservations,
    };
    #[cfg(any(test, feature = "test-support"))]
    pub use fsl_semantics_model::model::observation::{
        admit_leaf_for_test, admit_leaf_using_for_test, model_views_for_test, RawObject,
        RawPopulation, RawTypeIdentity, References,
    };
    pub mod document {
        #[cfg(any(test, feature = "test-support"))]
        pub use fsl_semantics_model::model::observation::document::{
            admit_leaf_for_test, admit_leaf_using_for_test, admit_parameters_for_test,
        };
        pub use fsl_semantics_model::model::observation::document::{
            admit_record_sample, unit_id_named, unit_name_of, ObservationRole,
        };
    }
}
pub mod operation {
    pub use fsl_semantics_model::model::operation::{
        operation_clause_member, operation_clause_member_fields, operation_text,
    };
}
pub mod origin {
    pub use fsl_semantics_model::model::origin::JsonValue;
}
pub mod population {
    pub use fsl_semantics_model::model::population::{
        admit_binding, admit_invocation, admit_invocation_bound, all_instances, decide_frame,
        lookup, AdmissionChargePoint, AdmissionIncomplete, AdmissionLimitKind, AdmissionMeter,
        AdmissionOutcome, AllInstancesOutcome, FrameCharge, FrameDecision, FrameDelta, FrameObject,
        FrameStop, InvocationBinding, InvocationContext, InvocationDelta, LookupKey, LookupOutcome,
        MemberFieldValues, PopulationAdmissionLimits, PopulationBinding, PopulationDocument,
        PopulationId, PopulationMember, ReferenceKey, ReferenceSet, SubtypeClosureIncomplete,
        TypedReference, ADMISSION_OWNER,
    };
}
pub mod qualified {
    pub use fsl_semantics_model::model::qualified::{
        resolve_systems, ModelAlias, ResolveFailure, ResolvedSystemsElement,
    };
}
pub mod refusal {
    pub use fsl_semantics_model::model::refusal::{
        EffectiveParameterType, Inexact, IntakeLimit, MemberPath, MemberRoot, MemberSegment,
        ModelRefusalCause, OfferedSelection, OwnedMemberPath, ParseMemberPathError, SignatureSite,
    };
    #[cfg(any(test, feature = "test-support"))]
    pub mod fixtures {
        pub use fsl_semantics_model::model::refusal::fixtures::exhaustive_samples;
    }
}
pub mod reward {
    pub use fsl_semantics_model::model::reward::{RewardEvaluationFailure, RewardEvaluator};
}
pub mod spelling {
    pub use fsl_semantics_model::model::spelling::{
        bounded_quantity_spelling, fsl_spelling, unit_spelling_by, AliasNode, AliasTree,
        MemberSlot, SourceSpellings, TypeView,
    };
}
pub mod state {
    pub use fsl_semantics_model::model::state::{
        population_covers, selected_declaration_tables, visit_state_objects_storage, CompositeBounds, MemberBound,
        ModelDeclarationTable, ModelState, RetainedModelFailure, StateField, StateModel,
        StateModelMembers, StateMutationAdmission, StateObject, StateObjects, StatePopulation,
        StateStorageSink, StateTypes,
    };
}
pub mod systems {
    pub use fsl_semantics_model::model::systems::{
        check_allocation, check_connection, classify, resolve_kind, AllocationCheckOutcome,
        ConditionFailure, ConnectionCheckOutcome, ConnectionOutcome, Kind, ResolvedElement,
        SystemsClassification,
    };
}
pub mod type_invariant {
    pub use fsl_semantics_model::model::type_invariant::{ClauseRole, TypeClauseRoles};
}
pub mod view_declarations {
    pub use fsl_semantics_model::model::view_declarations::{
        DeclarationIter, DeclarationRef, Declarations, MemberIter,
    };
}

#[cfg(any(test, feature = "test-support"))]
pub mod domain_package_fixture {
    pub use fsl_semantics_model::model::domain_package_fixture::DomainPackageRefFixture;
}
