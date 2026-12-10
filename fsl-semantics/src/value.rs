// SPDX-License-Identifier: AGPL-3.0-or-later
//! Explicit facade for ADR-011 §6.2 semantic-value paths.

// Keep the former crate-internal paths available to check/model/library code.
pub(crate) use fsl_semantics_value::value::{definition, limits, member, semantic_node, unit};

pub use fsl_semantics_value::value::{
    admit_ieee_profile, admit_selection, admit_unit_graph, always_roles, divide,
    native_diagnostics_catalog, qualification_roles, AdmittedIeeeProfile,
    AdmittedSelection, AcceptedPoint, CompoundUnitPreimage, DefinitionReference, DefinitionRole,
    DimensionEquivalencePreimage, DimensionPreimage, FairnessTarget, HeaderLayer, LayerForm,
    Member, ModelRole, ModelSubject, NATIVE_DIAGNOSTICS_IDENTITY, NodeOwner, NominalRefusal,
    OwnerSelection, OwnerSubject, TemporalRole, Trigger, TypeArgumentAlias, UnitPreimage,
    WitnessKind, WitnessRequest, identity_limit,
};

/// Closed enumeration identities and declaration admission.
pub mod enumeration {
    pub use fsl_semantics_value::value::enumeration::{
        enum_value_key, enum_value_key_in, mint_union_variant_id, mint_variant_id,
        AdmittedEnumDeclaration, EnumDeclarationPreimage, EnumMemberPreimage,
    };
}

/// Environment limits and stage-specific refusal construction.
pub mod environment_stage {
    pub use fsl_semantics_value::value::environment_stage::{
        membership_failure_cause, membership_failure_code, stage_failure, stage_limit,
        EnvironmentStageCause,
    };
}

/// Structural owner and node identity vocabulary.
pub mod identity {
    pub use fsl_semantics_value::value::identity::{
        InvalidModelOwner, InvalidSourceOwner, ModelOwner, ModelRootOwner, NodeRef, NodeTag,
        Owner, PlaceholderId, SourceOwner,
    };
}

/// Header layers and explicit witness requests.
pub mod layer {
    pub use fsl_semantics_value::value::layer::{HeaderLayer, LayerForm, WitnessKind, WitnessRequest};
}

/// Canonical structural paths for source and model nodes.
pub mod node_path {
    pub use fsl_semantics_value::value::node_path::{
        builtin_scalar_names, builtin_scalar_path, clock_binding_path, clock_place_path,
        declared_path, derived_path, enum_value_path, model_correspondence_path,
        model_declaration_path, model_member_path, model_root_path, node_key, owner_clause_path,
        plan_path, prefixed_declared_path, probabilistic_path, source_object_node_key,
        source_object_path, timed_root_name, timed_root_path, union_member_path,
        BuiltinScalar, NodePath,
    };
}

/// Typed payloads retained by nominal unit and enumeration declarations.
pub mod nominal_payload {
    pub use fsl_semantics_value::value::nominal_payload::{
        DimensionEquivalencePayload, DimensionPayload, EnumPayload, NominalPayload, UnitPayload,
    };
}
