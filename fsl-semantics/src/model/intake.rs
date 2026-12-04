// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-154: lift a spec-bundle to Semantic IR 2.0.0 bytes, admit them as a
//! domain package selection, and read the admitted document's IR nodes into
//! [`super::domain_package::DomainPackageRecord`]s.
//!
//! Three parts. [`lift_document`] wraps
//! `agent_ix_extraction_frontend::lift::lift`, the sole entry point that
//! turns a spec bundle plus its module roots into IR 2.0.0 document bytes
//! (FCD FR-091..097). [`admit`] runs FR-154's own four-check admission
//! table (`model-complete.md:58`) over a selection and a byte map, and
//! returns the package parsed once as a [`PackageDocument`], the only place
//! intake parses package bytes. [`read_records`] is the per-node reader:
//! it dispatches every `types[]`/`populations[]` entry purely by the
//! `meaning` its `kind` resolves to in the document's own `constructs[]`
//! table (FR-208), never by `kind.name`/`kind.module` directly; the exact
//! native Timestamp alias is the one value-type exception.
//!
//! **This reader binds only what FSpec admits and refuses everything else.**
//! It never invents a value and never drops data. Two shapes FCD emits
//! today are still FCD gaps: bare-string core kinds other than the native
//! Timestamp alias (`"scalar"`/`"record"`/...) declared directly in
//! `types[]`, and FCD's own identity form
//! (`ix://<pkg>/type/<id>`, `ix://<pkg>/field/<Owner>-<name>`) rather than
//! FSpec's (`ix://<pkg>/<id>`, `<owner>/<name>`). This reader refuses both
//! rather than working around them. A type's inline `relationships[]`
//! (model-complete.md's Relationships row: each end names an object type or
//! a process, carries a role and a multiplicity, and `direction` is the full
//! source-to-target/target-to-source/bidirectional/undirected vocabulary)
//! was a third gap -- FCD's old `verb`/`category`/`composite` shape carried
//! neither a role nor that direction vocabulary -- fixed upstream by FCD
//! #199/#200's `sourceEnd`/`targetEnd`/`role`/`direction` shape, so this
//! reader now reads it rather than refusing it. A non-empty operation
//! `frame` was a fourth gap, fixed by this reader's own FR-103
//! `resolve_pending_frames`/`resolve_frame_array`, which classifies each
//! `modifies`/`creates`/`deletes` entry into an [`OperationEffect`] rather
//! than refusing the frame outright.
#![allow(
    clippy::result_large_err,
    reason = "cold refusal path; ModelRefusalCause carries DeclarationKeys inline for typed model-admission failures"
)]

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::convert::Infallible;
use std::ops::{Deref, DerefMut};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use agent_ix_extraction_frontend::lift::{lift, LiftOutcome, LiftRequest};
pub use agent_ix_extraction_frontend::ArtifactInput;
use agent_ix_extraction_frontend::{
    assemble, extract, is_blocked, lower_bundle, resolve, validate, Bundle, Diagnostic, Envelope,
    ModuleManifest, Refusal,
};
use agent_ix_semantic_ir::json::{Json, ReadLimits};
use fsl_foundation::walk::{fold, Entered, Flow, Fold, Kids};
use serde_json::Value;

use crate::model::domain_package::{
    AliasTypeRecord, AllocationRecord, ClauseRecord, ComponentRecord, DeclaredSlot, DomainPackage,
    DomainPackageRecord, EndpointRecord, EnumRecord, Extent, FieldMemberRecord, MapTypeRecord,
    Multiplicity, NamespaceRecord, NamespaceTerm, NativeValueType, ObjectTypeRecord,
    OperationContractClause, OperationEffect, OperationMemberRecord, OperationParameterRecord,
    OperationResult, OptionTypeRecord, OriginalDeclaration, PackageDimensionRecord,
    PackageUnitRecord, PersistenceInterfaceRecord, PopulationRecord, PortDirection,
    RecordValueTypeRecord, RelationshipDirection, RelationshipEnd, RelationshipRecord,
    ScalarTypeRecord, ScalarValueDomain, SequenceTypeRecord, TuplePositionRecord,
    TupleValueTypeRecord, ValueBoundRecord, ValueTypeRef, VariantRecord,
};
use crate::model::normalize::{ModelRefusal, ModelRefusalCause, Refusals};
use crate::model::refusal::{Inexact, IntakeLimit, MemberPath, MemberRoot};
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_exact::{Cancel, CancelCause};
use filament_exact::{
    DecimalType, Integer, IntegerInterval, Presence, RationalDomain, RoundingMode, TextProfile,
    TextType, ValueType,
};
use fsl_foundation::diagnostic::{Code, JsonPointer};
use fsl_foundation::source::{LocatedSpan, Position};
use fsl_foundation::IntakeLimits;
use ix_trace_rs::implements;
use quire_canonical::Node;

/// The declared-unit name an `ix://filament/unit/<name>` reference names, `None`
/// for a reference of any other form.
#[ix_trace_rs::string_edge]
fn declared_unit_name(reference: &str) -> Option<&str> {
    reference.strip_prefix("ix://filament/unit/")
}

/// The kinds of checked node the exact-identity intake joins rows to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum DeclarationNodeKind {
    RecordValueType,
    ObjectType,
    Union,
    DeclaredUnit,
}

impl DeclarationNodeKind {
    /// The kind a checked node's `node_tag` and `semantic_form` name, `None`
    /// for any other node.
    #[ix_trace_rs::string_edge]
    fn of(node: &filament_contract_model::CheckedSemanticNodeV2) -> Option<Self> {
        match (node.node_tag.as_ref(), node.semantic_form.as_ref()) {
            ("model", "record_value_type") => Some(Self::RecordValueType),
            ("model", "object_type") => Some(Self::ObjectType),
            ("composite_type", "union") => Some(Self::Union),
            ("scalar_type", "unit") => Some(Self::DeclaredUnit),
            _ => None,
        }
    }

    /// The kind of node a declaration row of `form` joins to.
    fn of_form(form: filament_contract_model::SelectedExactDeclarationForm) -> Self {
        use filament_contract_model::SelectedExactDeclarationForm as Form;
        match form {
            Form::RecordValueType => Self::RecordValueType,
            Form::ObjectType => Self::ObjectType,
            Form::Union => Self::Union,
            Form::DeclaredUnit => Self::DeclaredUnit,
        }
    }
}

/// Whether this producer declaration row belongs to this emitted node and form.
///
/// This is a membership filter, not authentication of the opaque Exact payload;
/// the native identity join still validates the selected original declaration.
pub fn selected_exact_declaration_row_matches_node(
    row: &filament_contract_model::SelectedExactDeclarationRow,
    node: &filament_contract_model::CheckedSemanticNodeV2,
) -> bool {
    node.node_id == row.structural_node
        && DeclarationNodeKind::of(node) == Some(DeclarationNodeKind::of_form(row.form))
}

/// Whether this producer field row belongs to an emitted model record node.
/// This does not grant authority or replace the subsequent native field join.
pub fn selected_exact_field_row_matches_node(
    row: &filament_contract_model::SelectedExactFieldRow,
    node: &filament_contract_model::CheckedSemanticNodeV2,
) -> bool {
    node.node_id == row.record_node
        && DeclarationNodeKind::of(node) == Some(DeclarationNodeKind::RecordValueType)
}

/// Join the selected-model stage's producer rows to the declaration forms
/// admitted in `package`. Rows for declarations not present in this package
/// graph are outside the emitted projection and do not enter the witness.
///
/// The join charges `budget`, the caller's one finite native work and storage
/// allowance for the pass; this helper never creates, defaults or resets an
/// allowance, so two joins on the same budget are charged cumulatively
/// (FR-531, FR-358).
///
/// # Errors
///
/// IR's typed refusal, a budget denial (`ExhaustedWork` or
/// `ExhaustedStorage`) included.
pub fn selected_exact_identities_from_rows(
    package: &filament_contract_model::CheckedPackageV2,
    declaration_rows: &[filament_contract_model::SelectedExactDeclarationRow],
    field_rows: &[filament_contract_model::SelectedExactFieldRow],
    budget: &mut filament_contract_model::NativeJoinBudget,
) -> Result<
    filament_contract_model::SelectedExactIdentities,
    filament_contract_model::ExactTypeProjectionError,
> {
    filament_contract_model::SelectedExactIdentities::from_stage_rows(
        package,
        declaration_rows
            .iter()
            .filter(|row| {
                package
                    .resolved_graph()
                    .nodes
                    .iter()
                    .any(|node| selected_exact_declaration_row_matches_node(row, node))
            })
            .cloned(),
        field_rows
            .iter()
            .filter(|row| {
                package
                    .resolved_graph()
                    .nodes
                    .iter()
                    .any(|node| selected_exact_field_row_matches_node(row, node))
            })
            .cloned(),
        budget,
    )
}

/// Whether `refusal` is the caller's native budget running out rather than a
/// defect of the rows or the package (FR-358): a join that ran out of work or
/// storage says nothing about the identities it was joining.
pub fn is_native_budget_denial(
    refusal: &filament_contract_model::ExactTypeProjectionError,
) -> bool {
    use filament_contract_model::ExactTypeProjectionErrorCode as Code;
    matches!(refusal.code, Code::ExhaustedWork | Code::ExhaustedStorage)
}

/// The FR-255 setting a native budget denial names: `i2.work_units` for a
/// denied work charge, `i2.native_join_storage` for a denied storage charge,
/// and `None` for any other refusal.
pub fn native_budget_setting(
    refusal: &filament_contract_model::ExactTypeProjectionError,
) -> Option<fsl_foundation::Setting> {
    use filament_contract_model::ExactTypeProjectionErrorCode as Code;
    match refusal.code {
        Code::ExhaustedWork => Some(fsl_foundation::Setting::I2WorkUnits),
        Code::ExhaustedStorage => Some(fsl_foundation::Setting::I2NativeJoinStorage),
        _ => None,
    }
}

mod model_unit;
mod unit;
pub use model_unit::{
    compile_model_unit, compile_model_unit_with_causes, is_model_unit_source,
    package_input_from_sources, CompiledModelUnit,
};
pub(crate) use unit::SelectedModelsParts;
pub use unit::{
    admit_unit, admit_unit_with_cancel, admit_units_with_cancel, NormalizedModel,
    OperationClauseFailure, SelectedModel, SelectedModels, TypeInvariantFailure, UnitIntakeCause,
    UnitIntakeRefusal,
};
pub(crate) use unit::{normalize_model_with_provenance, NormalizedModelProvenance};

/// A Quire meaning id (FR-208): the sole legitimate way to determine what a
/// construct or type definition IS. Kind names and modules are never
/// matched directly; every reader dispatches on this table's values.
pub mod meaning {
    /// A domain object type: a `TypeDefinition` declaring an entity with
    /// fields, operations, relationships and an identity, read into an
    /// [`super::super::domain_package::ObjectTypeRecord`].
    pub const OBJECT_TYPE: &str = "filament.meaning.model.object-type/v1";
    /// A domain value type: a `TypeDefinition` naming a scalar bound to one
    /// of FSL's own native value types.
    pub const VALUE_TYPE: &str = "filament.meaning.model.value-type/v1";
    /// A record value type: a `TypeDefinition` whose fields carry no
    /// identity of their own (model-complete.md's grouped "Record value
    /// type, event type, ..." row), read into a
    /// [`super::super::domain_package::RecordValueTypeRecord`].
    pub const RECORD_VALUE_TYPE: &str = "filament.meaning.model.record-value-type/v1";
    /// An identity-free tuple value type with ordered ordinal positions.
    pub const TUPLE_VALUE_TYPE: &str = "filament.meaning.model.tuple-value-type/v1";
    /// A variant type: a `TypeDefinition` declaring one `enum` with one
    /// `variant` case per member.
    pub const VARIANT_TYPE: &str = "filament.meaning.model.variant-type/v1";
    /// A domain event type: a `TypeDefinition` declaring the shape of one
    /// event, read into a [`super::super::domain_package::EventTypeRecord`].
    pub const EVENT_TYPE: &str = "filament.meaning.model.event-type/v1";
    /// A state machine: a `TypeDefinition` declaring a type's states and
    /// transitions, read into a
    /// [`super::super::domain_package::StateMachineRecord`].
    pub const STATE_MACHINE: &str = "filament.meaning.model.state-machine/v1";
    /// A process: a `TypeDefinition` declaring a behavioural, non-object
    /// participant, read into a [`super::super::domain_package::ProcessRecord`].
    pub const PROCESS: &str = "filament.meaning.model.process/v1";
    /// A persistence interface: a `TypeDefinition` declaring a storage
    /// contract for a domain type, read into a
    /// [`super::super::domain_package::PersistenceInterfaceRecord`].
    pub const PERSISTENCE_INTERFACE: &str = "filament.meaning.model.persistence-interface/v1";
    /// A namespace: a `TypeDefinition` declaring a naming scope rather than
    /// an instantiable type, read into a
    /// [`super::super::domain_package::NamespaceRecord`].
    pub const NAMESPACE: &str = "filament.meaning.model.namespace/v1";
    /// A population declaration: a `populations[]` node naming the member
    /// types and the object-closure extent a domain package instantiates,
    /// read into a [`super::super::domain_package::PopulationRecord`].
    pub const POPULATION: &str = "filament.meaning.model.population/v1";
    /// FR-152's Part kind: a structural component instance owned by a
    /// composite type, read into a [`super::super::domain_package::ComponentRecord`].
    pub const SYSTEMS_PART: &str = "filament.meaning.systems.part/v1";
    /// FR-152's Port kind: a component's typed, directional interaction
    /// point, read into an [`super::super::domain_package::EndpointRecord`].
    pub const SYSTEMS_PORT: &str = "filament.meaning.systems.port/v1";
    /// FR-152's Interface kind: an object type carrying a `featureOrder`,
    /// read into an [`super::super::domain_package::ObjectTypeRecord`] with its
    /// interface features populated.
    pub const SYSTEMS_INTERFACE: &str = "filament.meaning.systems.interface/v1";
    /// FR-152's Connection kind: a wiring between two ports, read into a
    /// [`super::super::domain_package::RelationshipRecord`].
    pub const SYSTEMS_CONNECTION: &str = "filament.meaning.systems.connection/v1";
    /// FR-152's Allocation kind: an assignment of a Part, Port or operation
    /// to a Part, read into an [`super::super::domain_package::AllocationRecord`].
    pub const SYSTEMS_ALLOCATION: &str = "filament.meaning.systems.allocation/v1";

    /// Every meaning id FR-208 declares, as this reader knows it. A type's
    /// resolved meaning outside this closed list is not a real FR-208
    /// meaning at all (`invalid_model_binding`/`malformed-declaration`).
    pub const ALL: &[&str] = &[
        OBJECT_TYPE,
        VALUE_TYPE,
        RECORD_VALUE_TYPE,
        TUPLE_VALUE_TYPE,
        VARIANT_TYPE,
        EVENT_TYPE,
        STATE_MACHINE,
        PROCESS,
        PERSISTENCE_INTERFACE,
        NAMESPACE,
        POPULATION,
        SYSTEMS_PART,
        SYSTEMS_PORT,
        SYSTEMS_INTERFACE,
        SYSTEMS_CONNECTION,
        SYSTEMS_ALLOCATION,
    ];
}

/// A `typeRef` naming one of FSL's own native value types rather than a
/// node of any package: `ix://filament/native/<Name>`, declaring no node
/// (shared-grammar.md's `type-ref` production, ~:285-292). `<Name>` is
/// [`super::domain_package::NativeValueType`]'s own closed set -- the
/// unparameterized value-type keywords the grammar reserves (`Boolean`,
/// `Integer`, `Rational`, `Decimal`, `Float32`, `Float64`, `Text`). A
/// parameterized or generic form (`Int[..]`, `Decimal[..]`, `Reference<T>`,
/// a collection type) is never a bare native reference: FR-151's bounded
/// scalars (`model.Count`/`model.Small`) are package-declared
/// [`super::domain_package::ScalarTypeRecord`]s, and a relationship's own
/// end is read elsewhere, not through a field `typeRef`.
pub mod native {
    /// The prefix a native value type reference carries.
    pub const PREFIX: &str = "ix://filament/native/";

    /// The bare domain-package identity [`PREFIX`] is built from (ADR-010
    /// OBS-006, ADR-013 O-03): the reserved pseudo-package no domain package
    /// selection may name. [`super::admit`] refuses a selection naming it
    /// outright, before FR-154's own four-check admission table runs,
    /// because a package that *did* declare this identity would mint node
    /// identities of the exact `ix://filament/native/<Name>` shape
    /// `read_value_type_ref` always reads as a native reference
    /// first -- so any of that package's own declarations could never be
    /// reached through [`super::super::domain_package::ValueTypeRef::Package`],
    /// and it would silently share the native key space rather than merely
    /// refusing to resolve.
    ///
    /// Kept as its own constant rather than re-deriving it from [`PREFIX`]
    /// by string surgery at each use site, and pinned against `PREFIX` by
    /// this module's own test so the two cannot drift.
    pub const RESERVED_IDENTITY: &str = "filament/native";

    #[cfg(all(test, not(feature = "test-heavy")))]
    mod tests {
        use super::*;

        /// (#213 S-2) [`PREFIX`] and [`RESERVED_IDENTITY`] name the same
        /// pseudo-package; this pins them together so an edit to one alone
        /// cannot leave the other stale.
        #[test]
        fn reserved_identity_matches_native_prefix() {
            assert_eq!(PREFIX, format!("ix://{RESERVED_IDENTITY}/"));
        }
    }
}

/// FCD `agent_ix_extraction_frontend::lift` did not produce a document.
///
/// Wraps FCD's own outcome types rather than stringifying them (matching
/// `crate::command::extraction::ExtractionError`'s `Context(Vec<SemanticFailure>)`):
/// the caller's diagnostics stay FCD-owned and typed.
#[derive(Debug, thiserror::Error)]
pub enum LiftFailure {
    /// A scratch directory for `lift`'s required output path could not be
    /// created.
    #[error("could not create a scratch directory for lift output: {0}")]
    Scratch(#[source] std::io::Error),
    /// FCD refused the bundle outright (parse, manifest or module failure).
    #[error("bundle refused: {0}")]
    Refused(Refusal),
    /// FCD produced at least one blocking diagnostic (schema or rules
    /// failure); no document was written.
    #[error("{} blocking diagnostic(s)", .0.len())]
    Blocked(Vec<Diagnostic>),
}

/// A supplied inventory could not be lowered to one admitted Semantic IR package.
#[derive(Debug, thiserror::Error)]
pub enum InventoryPackageFailure {
    /// The caller's intake-byte ceiling was reached before the FCD inventory
    /// parser ran.
    #[error("inventory input bytes exceed the configured limit: {0}")]
    InputLimit(fsl_foundation::diagnostic::LimitExceeded),
    /// An embedded FCD inventory limit was reached before the FCD parser ran.
    #[error("inventory exceeds FCD {limit}: {actual} > {maximum}")]
    FcdLimit {
        /// FCD `limits.json` key.
        limit: &'static str,
        /// Maximum accepted value.
        maximum: usize,
        /// Observed inventory value.
        actual: usize,
    },
    /// Cancellation was observed between bounded FCD stages.
    #[error("inventory intake was cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// FCD refused the inventory or one of its explicit module roots.
    #[error("inventory refused: {0}")]
    Bundle(Refusal),
    /// FCD's embedded lowering-limit file could not be read.
    #[error("FCD limits are invalid: {0}")]
    Limits(#[source] agent_ix_extraction_frontend::limits::LimitsError),
    /// FCD's lowering emitted blocking diagnostics.
    #[error("{} blocking lowering diagnostic(s)", .0.len())]
    Lowering(Vec<Diagnostic>),
    /// FCD could not assemble its lowered package document.
    #[error("could not assemble inventory package: {0}")]
    Assemble(#[source] serde_json::Error),
    /// The assembled package failed FCD's Semantic IR validation.
    #[error("{} package validation diagnostic(s)", .0.len())]
    Validation(Vec<Diagnostic>),
    /// FSL intake refused the validated Semantic IR document.
    #[error("package intake refused: {0:?}")]
    Intake(ModelRefusal),
}

/// The FR-056 package produced from one exact FCD inventory, with its
/// authored bundle identity and artifact declarations retained for checking.
#[derive(Clone, Debug)]
pub struct InventoryPackage {
    /// Domain package documents admitted by FSL model intake.
    pub input: PackageInput,
    /// Identity of the FCD bundle's declared package.
    pub identity: String,
    /// Authored document id and object declaration, keyed by inventory path.
    pub artifacts: BTreeMap<String, InventoryArtifact>,
}

/// One artifact's FR-056 document identity and optional object type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InventoryArtifact {
    /// Frontmatter `id`.
    pub id: String,
    /// Frontmatter `object`, absent for composed or non-object documents.
    pub object: Option<String>,
    /// Whether one of the supplied module manifests declares this object type.
    pub object_type_available: bool,
}

/// Build and admit a domain package from the exact supplied artifact bytes.
///
/// Artifact paths are labels only. FCD reads only `module_roots`, which are
/// explicit caller inputs; no bundle directory or ambient module search is
/// consulted. The resulting package is admitted through FR-056's existing
/// `package_input` path.
#[implements(
    "FR-355-AC-1",
    "FR-355-AC-2",
    "FR-355-AC-3",
    "FR-355-AC-5",
    "FR-355-AC-7"
)]
pub fn package_input_from_inventory(
    root: &Path,
    inventory: &[ArtifactInput<'_>],
    module_roots: &[PathBuf],
    intake_bytes: u64,
    cancel: &Cancel,
) -> Result<InventoryPackage, InventoryPackageFailure> {
    let limits = agent_ix_extraction_frontend::Limits::declared()
        .map_err(InventoryPackageFailure::Limits)?;
    check_inventory_bounds(inventory, &limits, intake_bytes, cancel)?;
    let module_roots: Vec<_> = module_roots.iter().map(PathBuf::as_path).collect();
    let inventory_bundle = Bundle::from_inventory(root, inventory, &module_roots)
        .map_err(InventoryPackageFailure::Bundle)?;
    check_inventory_cancel(cancel)?;
    let package_identity = inventory_bundle.package().identity();
    let artifacts = inventory_bundle
        .documents()
        .iter()
        .map(|document| {
            (
                document.path().to_owned(),
                InventoryArtifact {
                    id: document.id().to_owned(),
                    object: document.object().map(str::to_owned),
                    object_type_available: document
                        .object()
                        .is_some_and(|object| inventory_bundle.object_type(object).is_some()),
                },
            )
        })
        .collect();
    let unsupported_object_paths: BTreeSet<_> = inventory_bundle
        .documents()
        .iter()
        .filter_map(|document| {
            document
                .object()
                .filter(|object| inventory_bundle.object_type(object).is_none())
                .map(|_| document.path().to_owned())
        })
        .collect();
    let lowering_bundle = if unsupported_object_paths.is_empty() {
        inventory_bundle
    } else {
        let lowering_inventory: Vec<_> = inventory
            .iter()
            .filter(|artifact| !unsupported_object_paths.contains(artifact.path))
            .cloned()
            .collect();
        Bundle::from_inventory(root, &lowering_inventory, &module_roots)
            .map_err(InventoryPackageFailure::Bundle)?
    };
    check_inventory_cancel(cancel)?;
    let extractions = extract(&lowering_bundle);
    check_inventory_cancel(cancel)?;
    let resolutions = resolve(&lowering_bundle, &extractions);
    check_inventory_cancel(cancel)?;
    let mut lowered = lower_bundle(&lowering_bundle, &extractions, &resolutions, &limits);
    check_inventory_cancel(cancel)?;
    let mut diagnostics = extractions.diagnostics;
    diagnostics.extend(lowered.diagnostics);
    if is_blocked(&diagnostics) {
        return Err(InventoryPackageFailure::Lowering(diagnostics));
    }
    // The Quire fence operation checks each extracted body independently.
    // Keeping FCD's artifact-level clauses here would make each synthetic
    // invariant selection parse unrelated original clause bodies first.
    for definition in &mut lowered.types {
        definition.clauses = None;
    }
    let manifests: Vec<_> = lowering_bundle
        .semantic_modules()
        .keys()
        .filter_map(|name| ModuleManifest::from_bundle(&lowering_bundle, name))
        .collect();
    check_inventory_cancel(cancel)?;
    let envelope = Envelope::new(&lowering_bundle, &manifests);
    let document = assemble(&envelope, &lowered.types, &lowered.constructs)
        .map_err(InventoryPackageFailure::Assemble)?;
    check_inventory_cancel(cancel)?;
    let document = validate(document).map_err(InventoryPackageFailure::Validation)?;
    check_inventory_cancel(cancel)?;
    let input = package_input([document.bytes()]).map_err(InventoryPackageFailure::Intake)?;
    check_inventory_cancel(cancel)?;
    Ok(InventoryPackage {
        input,
        identity: package_identity,
        artifacts,
    })
}

/// Bound the inventory before `Bundle::from_inventory` parses its documents.
#[implements("FR-355-AC-7")]
fn check_inventory_bounds(
    inventory: &[ArtifactInput<'_>],
    limits: &agent_ix_extraction_frontend::Limits,
    intake_bytes: u64,
    cancel: &Cancel,
) -> Result<(), InventoryPackageFailure> {
    check_inventory_cancel(cancel)?;
    if inventory.len() > limits.max_documents {
        return Err(InventoryPackageFailure::FcdLimit {
            limit: "maxDocuments",
            maximum: limits.max_documents,
            actual: inventory.len(),
        });
    }

    let mut total_bytes = 0u128;
    for artifact in inventory {
        check_inventory_cancel(cancel)?;
        if artifact.bytes.len() > limits.max_document_bytes {
            return Err(InventoryPackageFailure::FcdLimit {
                limit: "maxDocumentBytes",
                maximum: limits.max_document_bytes,
                actual: artifact.bytes.len(),
            });
        }
        let depth = artifact
            .path
            .split('/')
            .filter(|segment| !segment.is_empty())
            .count();
        if depth > limits.max_depth {
            return Err(InventoryPackageFailure::FcdLimit {
                limit: "maxDepth",
                maximum: limits.max_depth,
                actual: depth,
            });
        }
        total_bytes = total_bytes.saturating_add(artifact.bytes.len() as u128);
        if total_bytes > u128::from(intake_bytes) {
            return Err(InventoryPackageFailure::InputLimit(
                fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::Setting::IntakeInputBytes,
                    intake_bytes,
                    total_bytes,
                ),
            ));
        }
    }
    Ok(())
}

/// Poll cancellation between inventory preflight items and opaque FCD stages.
#[implements("FR-355-AC-7")]
fn check_inventory_cancel(cancel: &Cancel) -> Result<(), InventoryPackageFailure> {
    if cancel.poll() {
        if let Some(cause) = cancel.cause() {
            return Err(InventoryPackageFailure::Cancelled(cause));
        }
    }
    Ok(())
}

/// Lift one spec bundle to Semantic IR 2.0.0 document bytes.
///
/// `lift` (FCD FR-099) always writes its document to a required output
/// path; the diagnostics sidecar is skipped (`None`).
/// The scratch directory is removed when this function returns.
pub fn lift_document(bundle_root: &Path, module_roots: &[PathBuf]) -> Result<Vec<u8>, LiftFailure> {
    let scratch = tempfile::tempdir().map_err(LiftFailure::Scratch)?;
    let request = LiftRequest {
        bundle_root: bundle_root.to_path_buf(),
        module_roots: module_roots.to_vec(),
        out: scratch.path().join("document.json"),
        diagnostics: None,
    };
    match lift(&request) {
        LiftOutcome::Refused(refusal) => Err(LiftFailure::Refused(refusal)),
        LiftOutcome::Blocked { diagnostics } => Err(LiftFailure::Blocked(diagnostics)),
        LiftOutcome::Written { document, .. } => Ok(document),
    }
}

/// One admitted domain-package document.
///
/// Package bytes are read once by FCD's positioned duplicate-rejecting JSON
/// parser. The source-order tree is used to validate the semantic bundle and
/// to build the owned semantic read index, then dropped after the public
/// `serde_json::Value` view and those results have been retained. Parser
/// refusals use `quire-canonical` only to preserve established refusal detail.
/// Number spellings are checked before conversion, and the public tree keeps
/// the same serde value semantics as before.
///
/// Malformed JSON refuses at the package root with the reader's byte offset
/// (FR-260 B4). The first inexact RFC 8785 number refuses with its document
/// pointer before collection-limit and semantic admission checks (FR-056).
/// The caller's input-byte and sequence-maximum limits keep their existing
/// refusal causes. Every tree walk and deep-tree drop uses an explicit stack.
///
pub struct PackageDocument {
    /// The same document as a `serde_json::Value`.
    tree: Value,
    /// Owned result of semantic-IR validation while the source bundle was available.
    semantic_validation: Result<(), Vec<ModelRefusal>>,
    /// Owned typed read result for the admitted document.
    semantic: Option<SemanticReadIndex>,
}

#[derive(Default)]
struct SemanticReadIndex {
    reference_types: HashSet<DeclarationKey>,
    option_inners: HashMap<String, String>,
    member_options: HashMap<String, OwnedMemberOption>,
}

struct OwnedMemberOption {
    inner: String,
    spelling: agent_ix_semantic_ir::rules::OptionSpelling,
}

impl SemanticReadIndex {
    #[implements("NFR-141-AC-5")]
    fn from_bundle(bundle: &Json) -> Option<Self> {
        let document = agent_ix_semantic_ir::rules::Document::read(bundle)?;
        let package_identity = bundle
            .get("ir")?
            .get("package")?
            .get("identity")?
            .as_str()?;
        let mut index = Self::default();
        for definition in document.types {
            let Some(identity) = definition.get("identity").and_then(Json::as_str) else {
                continue;
            };
            if matches!(
                document.resolve(identity),
                Some(agent_ix_semantic_ir::rules::Resolved::Node(node))
                    if node.get("kind").and_then(Json::as_str) == Some("reference")
            ) {
                index
                    .reference_types
                    .insert(declaration_key(package_identity, identity));
            }
            if let Some(inner) = document.option_inner(identity) {
                index
                    .option_inners
                    .entry(identity.to_owned())
                    .or_insert_with(|| inner.to_owned());
            }
            let members = definition
                .get("fields")
                .and_then(Json::as_array)
                .into_iter()
                .flatten()
                .chain(
                    definition
                        .get("operations")
                        .and_then(Json::as_array)
                        .into_iter()
                        .flatten()
                        .flat_map(|operation| {
                            operation
                                .get("params")
                                .and_then(Json::as_array)
                                .into_iter()
                                .flatten()
                        }),
                );
            for member in members {
                let Some(member_identity) = member.get("identity").and_then(Json::as_str) else {
                    continue;
                };
                if let Some(option) = document.member_option(member) {
                    index
                        .member_options
                        .entry(member_identity.to_owned())
                        .or_insert_with(|| OwnedMemberOption {
                            inner: option.inner.to_owned(),
                            spelling: option.spelling,
                        });
                }
            }
        }
        Some(index)
    }

    fn option_inner(&self, identity: &str) -> Option<&str> {
        self.option_inners.get(identity).map(String::as_str)
    }
}

/// Names the type only: `Value` and `Json` format by recursion, once per
/// level, so a derived `Debug` would overflow the stack on a deep document.
impl std::fmt::Debug for PackageDocument {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PackageDocument").finish_non_exhaustive()
    }
}

impl Drop for PackageDocument {
    /// Drops the `serde_json` tree without recursing: `Value`'s own drop uses
    /// one native frame per level.
    fn drop(&mut self) {
        quire_canonical::drop_value(std::mem::take(&mut self.tree));
    }
}

impl PackageDocument {
    /// Parses package document bytes once.
    ///
    /// Input over the caller's `input_bytes` limit refuses
    /// `resource_exhausted`/`intake-limit-exceeded` naming the limit and its
    /// bound. A read that cannot reserve memory refuses
    /// `resource_exhausted`/`allocation-failed` carrying the bytes requested.
    /// Bytes the shared reader refuses as malformed refuse
    /// `invalid_model_binding`/`malformed-declaration` against the document
    /// root `$`, carrying the reader's byte offset. A document holding a
    /// number with no exact RFC 8785 spelling refuses `noncanonical_wire`
    /// (`inexact-integer` or `inexact-number`) at that number's pointer.
    pub fn parse(bytes: &[u8], limits: IntakeLimits) -> Result<Self, ModelRefusal> {
        let bundle = parse_bundle(bytes, limits.input_bytes)?;
        Self::from_bundle(bundle, limits)
    }

    fn from_bundle(bundle: Arc<Json>, limits: IntakeLimits) -> Result<Self, ModelRefusal> {
        let prepared = Self::prepare_bundle(&bundle, limits)?;
        Self::from_prepared(bundle, prepared)
    }

    #[implements("FR-056-AC-2")]
    fn prepare_bundle(
        bundle: &agent_ix_semantic_ir::json::Json,
        limits: IntakeLimits,
    ) -> Result<PreparedPackageDocument, ModelRefusal> {
        let ir = bundle.get("ir").ok_or_else(|| {
            malformed_declaration(
                "$".to_owned(),
                None,
                None,
                MemberPath::new(MemberRoot::Package),
                "package document bundle has no ir member".to_owned(),
            )
        })?;
        check_json_collection_maxima(ir, limits.sequence_maximum)?;
        Ok(PreparedPackageDocument {
            diagnostics: agent_ix_semantic_ir::decide(bundle).diagnostics,
            semantic: SemanticReadIndex::from_bundle(bundle),
        })
    }

    #[implements("FR-056-AC-2")]
    fn from_prepared(
        bundle: Arc<agent_ix_semantic_ir::json::Json>,
        prepared: PreparedPackageDocument,
    ) -> Result<Self, ModelRefusal> {
        let ir = bundle.get("ir").ok_or_else(|| {
            malformed_declaration(
                "$".to_owned(),
                None,
                None,
                MemberPath::new(MemberRoot::Package),
                "package document bundle has no ir member".to_owned(),
            )
        })?;
        let tree = value_from_json(ir).map_err(view_refusal)?;
        let mut document = Self {
            tree,
            semantic_validation: Ok(()),
            semantic: prepared.semantic,
        };
        document.semantic_validation = compute_semantic_validation(&document, prepared.diagnostics);
        Ok(document)
    }

    /// FR-506: refuses the first declared collection maximum, in document
    /// order, above `bound` (`model.sequence_maximum`): the `upper` of a
    /// field's, an operation parameter's or an operation result's
    /// multiplicity, in every type, used or not. A multiplicity with no
    /// `upper` declares no maximum.
    #[implements("FR-506-AC-2")]
    fn check_collection_maxima(&self, bound: u32) -> Result<(), ModelRefusal> {
        let multiplicity_upper = |holder: &Value| {
            holder
                .get("multiplicity")
                .and_then(|multiplicity| multiplicity.get("upper"))
                .and_then(Value::as_u64)
        };
        let exceeds =
            |holder: &Value| multiplicity_upper(holder).filter(|upper| *upper > u64::from(bound));
        fn elements<'v>(holder: &'v Value, name: &str) -> impl Iterator<Item = &'v Value> + 'v {
            holder
                .get(name)
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
        }
        for declared in elements(&self.tree, "types") {
            for holder in elements(declared, "fields") {
                if let Some(upper) = exceeds(holder) {
                    return Err(sequence_maximum_exceeded(bound, upper));
                }
            }
            for operation in elements(declared, "operations") {
                for holder in elements(operation, "params").chain(operation.get("returns")) {
                    if let Some(upper) = exceeds(holder) {
                        return Err(sequence_maximum_exceeded(bound, upper));
                    }
                }
            }
        }
        Ok(())
    }

    /// The parsed document.
    pub fn tree(&self) -> &Value {
        &self.tree
    }
}

struct PreparedPackageDocument {
    diagnostics: Vec<agent_ix_semantic_ir::diag::Located>,
    semantic: Option<SemanticReadIndex>,
}

#[implements("FR-056-AC-2")]
fn parse_bundle(bytes: &[u8], max_input_bytes: u64) -> Result<Arc<Json>, ModelRefusal> {
    let ir = parse_rejecting_json(bytes, max_input_bytes)?;
    if let Some((pointer, inexact, lexeme)) = first_inexact_json_number(&ir) {
        return Err(noncanonical_number(pointer, inexact, lexeme));
    }
    check_semantic_numbers(&ir)?;
    Ok(Arc::new(Json::Object(vec![("ir".to_owned(), ir)])))
}

#[implements("FR-260-AC-5")]
fn parse_rejecting_json(bytes: &[u8], max_input_bytes: u64) -> Result<Json, ModelRefusal> {
    let length = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    if length > max_input_bytes {
        return Err(input_bytes_exceeded(max_input_bytes, length));
    }
    let text = match std::str::from_utf8(bytes) {
        Ok(text) => text,
        Err(_) => {
            return match quire_canonical::read(bytes, max_input_bytes) {
                Err(error) => Err(read_refusal(error, max_input_bytes, length)),
                Ok(_) => Err(malformed_declaration(
                    "$".to_owned(),
                    None,
                    None,
                    MemberPath::new(MemberRoot::Package),
                    "package document is not UTF-8".to_owned(),
                )),
            };
        }
    };
    match agent_ix_semantic_ir::json::parse_rejecting_duplicates_with(
        text,
        ReadLimits {
            max_bytes: bytes.len(),
            max_depth: None,
        },
    ) {
        Ok(json) => Ok(json),
        Err(parser_error) => match quire_canonical::read(bytes, max_input_bytes) {
            Err(error) => Err(read_refusal(error, max_input_bytes, length)),
            Ok(_) => Err(malformed_declaration(
                "$".to_owned(),
                None,
                None,
                MemberPath::new(MemberRoot::Package),
                format!(
                    "package document is malformed JSON at byte {}: {}",
                    parser_error.offset, parser_error.message
                ),
            )),
        },
    }
}

#[implements("FR-056-AC-2")]
fn first_inexact_json_number(root: &Json) -> Option<(JsonPointer, Inexact, &str)> {
    enum Step<'a> {
        Member(&'a str),
        Element(usize),
    }
    enum Children<'a> {
        Items(std::iter::Enumerate<std::slice::Iter<'a, Json>>),
        Members(std::slice::Iter<'a, (String, Json)>),
    }

    let mut open: Vec<(Option<Step<'_>>, Children<'_>)> = Vec::new();
    let mut next = Some((None, root));
    loop {
        if let Some((step, value)) = next.take() {
            match value {
                Json::Number(lexeme) => {
                    if let Some(inexact) = inexactness_json(lexeme) {
                        let pointer = open
                            .iter()
                            .filter_map(|(step, _)| step.as_ref())
                            .chain(step.as_ref())
                            .fold(JsonPointer::root(), |pointer, step| match step {
                                Step::Member(name) => pointer.key(name),
                                Step::Element(index) => pointer.key(&index.to_string()),
                            });
                        return Some((pointer, inexact, lexeme));
                    }
                }
                Json::Array(items) => open.push((step, Children::Items(items.iter().enumerate()))),
                Json::Object(members) => open.push((step, Children::Members(members.iter()))),
                Json::Null | Json::Bool(_) | Json::Str(_) => {}
            }
        }
        let (_, children) = open.last_mut()?;
        let child = match children {
            Children::Items(items) => items
                .next()
                .map(|(index, item)| (Step::Element(index), item)),
            Children::Members(members) => members
                .next()
                .map(|(name, value)| (Step::Member(name), value)),
        };
        match child {
            Some((step, value)) => next = Some((Some(step), value)),
            None => {
                open.pop();
            }
        }
    }
}

#[implements("FR-056-AC-2")]
fn inexactness_json(lexeme: &str) -> Option<Inexact> {
    let written = Decimal::of(lexeme);
    if written.is_whole_beyond_2_53() {
        return Some(Inexact::Integer);
    }
    let value = lexeme
        .parse::<f64>()
        .ok()
        .filter(|value| value.is_finite())?;
    let mut spelled = Spelled::default();
    let Ok(()) =
        quire_canonical::Writer::new(&mut spelled, quire_canonical::Limits::new(64)).number(value)
    else {
        return Some(Inexact::Number);
    };
    let exact = spelled
        .text()
        .is_some_and(|text| written.same_value(&Decimal::of(text)));
    (!exact).then_some(Inexact::Number)
}

#[implements("FR-056-AC-2")]
fn check_semantic_numbers(root: &Json) -> Result<(), ModelRefusal> {
    let mut open = vec![root];
    while let Some(value) = open.pop() {
        match value {
            Json::Null | Json::Bool(_) | Json::Str(_) => {}
            Json::Number(lexeme) => {
                let representable = if lexeme
                    .bytes()
                    .any(|byte| matches!(byte, b'.' | b'e' | b'E'))
                {
                    lexeme
                        .parse::<f64>()
                        .ok()
                        .filter(|value| value.is_finite())
                        .and_then(serde_json::Number::from_f64)
                        .is_some()
                } else {
                    lexeme.parse::<serde_json::Number>().is_ok()
                };
                if !representable {
                    return Err(unrepresentable_number_refusal(lexeme));
                }
            }
            Json::Array(items) => open.extend(items.iter()),
            Json::Object(members) => open.extend(members.iter().map(|(_, value)| value)),
        }
    }
    Ok(())
}

#[implements("NFR-141-AC-5")]
fn check_json_collection_maxima(root: &Json, bound: u32) -> Result<(), ModelRefusal> {
    fn elements<'a>(holder: &'a Json, name: &str) -> impl Iterator<Item = &'a Json> + 'a {
        holder
            .get(name)
            .and_then(Json::as_array)
            .into_iter()
            .flatten()
    }
    fn upper(holder: &Json) -> Option<u64> {
        match holder.get("multiplicity")?.get("upper")? {
            Json::Number(lexeme) => lexeme.parse::<u64>().ok(),
            _ => None,
        }
    }
    for declared in elements(root, "types") {
        for holder in elements(declared, "fields") {
            if let Some(actual) = upper(holder).filter(|actual| *actual > u64::from(bound)) {
                return Err(sequence_maximum_exceeded(bound, actual));
            }
        }
        for operation in elements(declared, "operations") {
            for holder in elements(operation, "params").chain(operation.get("returns")) {
                if let Some(actual) = upper(holder).filter(|actual| *actual > u64::from(bound)) {
                    return Err(sequence_maximum_exceeded(bound, actual));
                }
            }
        }
    }
    Ok(())
}

fn unrepresentable_number_refusal(lexeme: &str) -> ModelRefusal {
    malformed_declaration(
        "$".to_owned(),
        None,
        None,
        MemberPath::new(MemberRoot::Package),
        format!("package document number {lexeme} has no serde_json representation"),
    )
}

/// FR-260 B5: a package document of `actual` bytes is over
/// `intake.input_bytes` at `bound`.
fn input_bytes_exceeded(bound: u64, actual: u64) -> ModelRefusal {
    limit_exceeded(IntakeLimit::InputBytes, bound, actual)
}

/// FR-506: a package document declares a collection maximum of `actual`, over
/// `model.sequence_maximum` at `bound`.
fn sequence_maximum_exceeded(bound: u32, actual: u64) -> ModelRefusal {
    limit_exceeded(IntakeLimit::SequenceMaximum, u64::from(bound), actual)
}

/// ADR-011 Limits: a package document reached `limit`, whose bound is
/// `bound` and whose measure reached `actual`.
fn limit_exceeded(limit: IntakeLimit, bound: u64, actual: u64) -> ModelRefusal {
    ModelRefusal {
        code: Code::ResourceExhausted,
        cause: ModelRefusalCause::IntakeLimitExceeded {
            limit,
            bound,
            actual,
        },
        detail: format!(
            "package document exceeds intake's {} limit of {bound}",
            limit.as_str()
        ),
    }
}

/// [`PackageDocument::parse`]'s refusal for a refusal of the shared reader.
fn read_refusal(error: quire_canonical::ReadError, bound: u64, actual: u64) -> ModelRefusal {
    match error {
        quire_canonical::ReadError::Malformed { offset, kind } => malformed_declaration(
            "$".to_owned(),
            None,
            None,
            MemberPath::new(MemberRoot::Package),
            format!("package document is malformed JSON at byte {offset}: {kind}"),
        ),
        // A repeated name is malformed I-JSON at the later member's name.
        quire_canonical::ReadError::DuplicateName { offset, .. } => malformed_declaration(
            "$".to_owned(),
            None,
            None,
            MemberPath::new(MemberRoot::Package),
            format!("package document is malformed JSON at byte {offset}: duplicate member name"),
        ),
        quire_canonical::ReadError::Limit(_) => input_bytes_exceeded(bound, actual),
        quire_canonical::ReadError::Allocation { requested } => allocation_failed(requested),
        quire_canonical::ReadError::NumberOutOfRange {
            pointer, lexeme, ..
        } => match out_of_range_number(&pointer, &lexeme) {
            Some((document_pointer, inexact)) => {
                noncanonical_number(document_pointer, inexact, &lexeme)
            }
            None => malformed_declaration(
                "$".to_owned(),
                None,
                None,
                MemberPath::new(MemberRoot::Package),
                format!("package document number {lexeme} has no finite double"),
            ),
        },
        other => malformed_declaration(
            "$".to_owned(),
            None,
            None,
            MemberPath::new(MemberRoot::Package),
            format!("package document could not be read: {other}"),
        ),
    }
}

/// The pointer and cause of a number the shared reader refused for having no
/// finite double (FR-056): a whole value beyond ±2^53, exponent forms
/// included, is [`Inexact::Integer`]; any other is [`Inexact::Number`]. Decided
/// on the lexeme's digits alone, never through a double. `None` only when the
/// reader's `pointer` is not RFC 6901, which it never produces.
pub(super) fn out_of_range_number(pointer: &str, lexeme: &str) -> Option<(JsonPointer, Inexact)> {
    let pointer = pointer.parse().ok()?;
    let inexact = if Decimal::of(lexeme).is_whole_beyond_2_53() {
        Inexact::Integer
    } else {
        Inexact::Number
    };
    Some((pointer, inexact))
}

/// FR-056: the package document's number `lexeme`, at `document_pointer`,
/// has no exact RFC 8785 spelling, for the reason `inexact` names.
fn noncanonical_number(
    document_pointer: JsonPointer,
    inexact: Inexact,
    lexeme: &str,
) -> ModelRefusal {
    let pointer = document_pointer.as_str();
    let detail = match inexact {
        Inexact::Integer => format!(
            "package document number {lexeme} at {pointer:?} denotes a whole value beyond \
             ±2^53, which RFC 8785 cannot encode exactly"
        ),
        Inexact::Number => format!(
            "package document number {lexeme} at {pointer:?} is not the value of its nearest \
             double's shortest round-trip text, which RFC 8785 encodes in its place"
        ),
    };
    ModelRefusal {
        code: Code::NoncanonicalWire,
        detail,
        cause: ModelRefusalCause::NoncanonicalNumber {
            inexact,
            document_pointer,
        },
    }
}

/// 2^53 in decimal: the largest magnitude up to which every whole number
/// has an exact IEEE 754 double, and so an exact RFC 8785 spelling.
const TWO_TO_THE_53: &[u8] = b"9007199254740992";

/// The exact value of a decimal number's text: `digits × 10^shift`, where
/// `digits` are its significant digits, with no leading and no trailing
/// zero. Read from an RFC 8259 number lexeme, or from the RFC 8785 spelling
/// of a double, in time linear in the text and with nothing
/// allocated. The exponent accumulates saturating at `u64::MAX`; a text is
/// far shorter than that, so a saturated exponent decides every comparison
/// as the exact one would.
struct Decimal<'t> {
    negative: bool,
    integer: &'t str,
    fraction: &'t str,
    /// Zeros before the first significant digit.
    leading: usize,
    /// The number of significant digits; zero for the value zero.
    significant: usize,
    shift: i128,
}

impl<'t> Decimal<'t> {
    #[ix_trace_rs::string_edge]
    fn of(text: &'t str) -> Self {
        let (negative, unsigned) = match text.strip_prefix('-') {
            Some(unsigned) => (true, unsigned),
            None => (false, text),
        };
        let (mantissa, exponent) = unsigned.split_once(['e', 'E']).unwrap_or((unsigned, ""));
        let (integer, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
        let digits = || integer.bytes().chain(fraction.bytes());
        let total = integer.len() + fraction.len();
        let leading = digits().take_while(|digit| *digit == b'0').count();
        let trailing = if leading == total {
            0
        } else {
            fraction
                .bytes()
                .rev()
                .chain(integer.bytes().rev())
                .take_while(|digit| *digit == b'0')
                .count()
        };
        let (exponent_negative, exponent) = match exponent.strip_prefix('-') {
            Some(magnitude) => (true, magnitude),
            None => (false, exponent.strip_prefix('+').unwrap_or(exponent)),
        };
        let magnitude = i128::from(exponent.bytes().fold(0u64, |value, digit| {
            value
                .saturating_mul(10)
                .saturating_add(u64::from(digit.saturating_sub(b'0')))
        }));
        let exponent = if exponent_negative {
            -magnitude
        } else {
            magnitude
        };
        Self {
            negative,
            integer,
            fraction,
            leading,
            significant: total - leading - trailing,
            shift: exponent - count(fraction.len()) + count(trailing),
        }
    }

    /// The significant digits, as ASCII bytes.
    fn digits(&self) -> impl Iterator<Item = u8> + '_ {
        self.integer
            .bytes()
            .chain(self.fraction.bytes())
            .skip(self.leading)
            .take(self.significant)
    }

    /// Whether the value is whole and its magnitude exceeds 2^53. Because
    /// the digits end in a non-zero digit, the value is whole exactly when
    /// `shift >= 0`, and then it has `significant + shift` digits.
    fn is_whole_beyond_2_53(&self) -> bool {
        if self.significant == 0 || self.shift < 0 {
            return false;
        }
        match (count(self.significant) + self.shift).cmp(&count(TWO_TO_THE_53.len())) {
            std::cmp::Ordering::Less => false,
            std::cmp::Ordering::Greater => true,
            // Equal lengths: the digits, then `shift` zeros, compared with
            // 2^53's digit by digit. `shift` is at most 16 here.
            std::cmp::Ordering::Equal => {
                let zeros = usize::try_from(self.shift).unwrap_or(usize::MAX);
                self.digits()
                    .chain(std::iter::repeat_n(b'0', zeros))
                    .cmp(TWO_TO_THE_53.iter().copied())
                    .is_gt()
            }
        }
    }

    /// Whether `self` and `other` denote the same exact value. Zero has no
    /// sign: `-0` and `0` are equal.
    fn same_value(&self, other: &Decimal<'_>) -> bool {
        if self.significant == 0 || other.significant == 0 {
            return self.significant == other.significant;
        }
        self.negative == other.negative
            && self.significant == other.significant
            && self.shift == other.shift
            && self.digits().eq(other.digits())
    }
}

/// `length`, a byte count of one text, as a wide signed integer.
fn count(length: usize) -> i128 {
    // A slice length is at most `isize::MAX`: lossless.
    i128::try_from(length).unwrap_or(i128::MAX)
}

/// Why `number` has no exact RFC 8785 spelling, or `None` when it has one
/// (FR-056). A whole value beyond ±2^53 is [`Inexact::Integer`], decided on
/// the text alone. Otherwise the number is exact when its text's value
/// equals the value of the shortest round-trip text of its nearest double,
/// the text RFC 8785 writes: `0.1`, `1.0`, `-0` and `5e-324` are exact,
/// `0.1000000000000000000001`, `9007199254740993.5` and the underflowing
/// `1e-400` are [`Inexact::Number`]. Both comparisons are exact decimal
/// reasoning over digits; no floating-point arithmetic decides either.
pub(super) fn inexactness(number: quire_canonical::Number<'_>) -> Option<Inexact> {
    let written = Decimal::of(number.text());
    if written.is_whole_beyond_2_53() {
        return Some(Inexact::Integer);
    }
    // The text quire-canonical writes for the double is RFC 8785's: the
    // shortest round-trip text, the closest of those and then the even digit
    // on a tie.
    let mut spelled = Spelled::default();
    let Ok(()) = quire_canonical::Writer::new(&mut spelled, quire_canonical::Limits::new(64))
        .number(number.value())
    else {
        return Some(Inexact::Number);
    };
    let exact = spelled
        .text()
        .is_some_and(|text| written.same_value(&Decimal::of(text)));
    (!exact).then_some(Inexact::Number)
}

/// A [`quire_canonical::Sink`] holding one number's RFC 8785 text: at most 25
/// bytes, so it needs no allocation.
#[derive(Default)]
struct Spelled {
    bytes: [u8; 32],
    length: usize,
}

impl Spelled {
    fn text(&self) -> Option<&str> {
        std::str::from_utf8(self.bytes.get(..self.length)?).ok()
    }
}

impl quire_canonical::Sink for Spelled {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), quire_canonical::Error> {
        let end = self.length + bytes.len();
        let room =
            self.bytes
                .get_mut(self.length..end)
                .ok_or(quire_canonical::Error::Internal {
                    invariant: "a number's RFC 8785 text fits 32 bytes",
                })?;
        room.copy_from_slice(bytes);
        self.length = end;
        Ok(())
    }
}

/// The RFC 6901 pointer, the reason and the lexeme of the first number of
/// `root`, in document order, that has no exact RFC 8785 spelling
/// ([`inexactness`]); `None` when every number has one. Walked over an
/// explicit heap stack, so a document of any depth is walked on any thread
/// stack.
pub(super) fn first_inexact_number(
    root: quire_canonical::NodeRef<'_>,
) -> Option<(JsonPointer, Inexact, &str)> {
    /// How a value is reached from the container holding it.
    enum Step<'d> {
        Member(&'d str),
        Element(usize),
    }
    /// The values of one open container not yet walked.
    enum Children<'d> {
        Items(std::iter::Enumerate<quire_canonical::Items<'d>>),
        Members(quire_canonical::Members<'d>),
    }
    // Each open container, with the step that reached it (`None` for the
    // root).
    let mut open: Vec<(Option<Step<'_>>, Children<'_>)> = Vec::new();
    let mut next = Some((None, root));
    loop {
        if let Some((step, value)) = next.take() {
            match value.node() {
                Node::Number(number) => {
                    if let Some(inexact) = inexactness(number) {
                        let steps = open.iter().filter_map(|(step, _)| step.as_ref());
                        let pointer = steps.chain(step.as_ref()).fold(
                            JsonPointer::root(),
                            |pointer, step| match step {
                                Step::Member(name) => pointer.key(name),
                                Step::Element(index) => pointer.key(&index.to_string()),
                            },
                        );
                        return Some((pointer, inexact, number.text()));
                    }
                }
                Node::Array(items) => open.push((step, Children::Items(items.enumerate()))),
                Node::Object(members) => open.push((step, Children::Members(members))),
                Node::Null | Node::Bool(_) | Node::String(_) => {}
            }
        }
        let (_, children) = open.last_mut()?;
        let child = match children {
            Children::Items(items) => items
                .next()
                .map(|(index, item)| (Step::Element(index), item)),
            Children::Members(members) => members
                .next()
                .map(|(name, value)| (Step::Member(name), value)),
        };
        match child {
            Some((step, value)) => next = Some((Some(step), value)),
            None => {
                open.pop();
            }
        }
    }
}

/// FR-259 B6: reading a package document could not reserve
/// `requested` bytes of memory.
fn allocation_failed(requested: usize) -> ModelRefusal {
    ModelRefusal {
        code: Code::ResourceExhausted,
        cause: ModelRefusalCause::AllocationFailed { requested },
        detail: format!(
            "reading the package document could not reserve {requested} bytes of memory"
        ),
    }
}

/// Why constructing an admission view returned no tree.
#[derive(Debug, PartialEq, Eq)]
enum BuildFault<E> {
    /// A scalar's conversion failed.
    Scalar(E),
    /// The walk finished with no value for the root: a reader tree always
    /// has one, so this is a bug, reported rather than guessed past.
    Empty,
}

/// Builds the admission view from the semantic tree without recursion.
fn value_from_json(root: &agent_ix_semantic_ir::json::Json) -> Result<Value, BuildFault<&str>> {
    use agent_ix_semantic_ir::json::Json;

    enum Work<'a> {
        Visit(&'a Json),
        Array(usize),
        Object(&'a [(String, Json)]),
    }

    let mut work = vec![Work::Visit(root)];
    let mut values = Vec::<Value>::new();
    while let Some(item) = work.pop() {
        match item {
            Work::Visit(Json::Null) => values.push(Value::Null),
            Work::Visit(Json::Bool(value)) => values.push(Value::Bool(*value)),
            Work::Visit(Json::Str(value)) => values.push(Value::String(value.clone())),
            Work::Visit(Json::Number(lexeme)) => {
                let number = if lexeme
                    .bytes()
                    .any(|byte| matches!(byte, b'.' | b'e' | b'E'))
                {
                    lexeme
                        .parse::<f64>()
                        .ok()
                        .and_then(serde_json::Number::from_f64)
                } else {
                    lexeme.parse::<serde_json::Number>().ok()
                };
                let Some(number) = number else {
                    values.into_iter().for_each(quire_canonical::drop_value);
                    return Err(BuildFault::Scalar(lexeme));
                };
                values.push(Value::Number(number));
            }
            Work::Visit(Json::Array(items)) => {
                work.push(Work::Array(items.len()));
                work.extend(items.iter().rev().map(Work::Visit));
            }
            Work::Visit(Json::Object(members)) => {
                work.push(Work::Object(members));
                work.extend(members.iter().rev().map(|(_, value)| Work::Visit(value)));
            }
            Work::Array(length) => {
                let children = values.split_off(values.len() - length);
                values.push(Value::Array(children));
            }
            Work::Object(members) => {
                let children = values.split_off(values.len() - members.len());
                let mut object = serde_json::Map::new();
                for ((key, _), value) in members.iter().zip(children) {
                    object.insert(key.clone(), value);
                }
                values.push(Value::Object(object));
            }
        }
    }
    values.pop().ok_or(BuildFault::Empty)
}

/// The refusal for an admission view that could not be constructed.
fn view_refusal(fault: BuildFault<&str>) -> ModelRefusal {
    let detail = match fault {
        BuildFault::Scalar(lexeme) => {
            format!("package document number {lexeme} has no serde_json representation")
        }
        BuildFault::Empty => "package document read to a tree with no root".to_owned(),
    };
    malformed_declaration(
        "$".to_owned(),
        None,
        None,
        MemberPath::new(MemberRoot::Package),
        detail,
    )
}

/// The package input FR-056 names: each supplied domain package document
/// keyed by the identity it declares. A source `model` selects a document by
/// that identity alone.
pub struct PackageInput {
    bytes: BTreeMap<String, Arc<Vec<u8>>>,
    parsed: Mutex<HashMap<String, CachedPackageDocument>>,
    parse_count: AtomicUsize,
}

struct CachedPackageDocument {
    bundle: Option<Arc<Json>>,
    // Keep the request's parsed document alive so later admissions can reuse it.
    document: Option<Arc<PackageDocument>>,
}

/// A package identity held by both inputs of [`PackageInput::append`].
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{0}")]
pub struct DuplicatePackageIdentity(pub String);

impl PackageInput {
    /// Creates an empty request-local package input.
    pub fn new() -> Self {
        Self {
            bytes: BTreeMap::new(),
            parsed: Mutex::new(HashMap::new()),
            parse_count: AtomicUsize::new(0),
        }
    }

    /// Returns the package-document parser calls recorded for this input.
    pub fn parse_count(&self) -> usize {
        self.parse_count.load(Ordering::Relaxed)
    }

    fn cache(&self, identity: String, bundle: Arc<agent_ix_semantic_ir::json::Json>) {
        self.parsed
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .insert(
                identity,
                CachedPackageDocument {
                    bundle: Some(bundle),
                    document: None,
                },
            );
    }

    fn record_parse(&self) {
        self.parse_count.fetch_add(1, Ordering::Relaxed);
    }

    #[implements("NFR-141-AC-30")]
    fn parse_once(
        &self,
        identity: &str,
        bytes: &[u8],
        limits: IntakeLimits,
    ) -> Result<Arc<PackageDocument>, ModelRefusal> {
        let mut parsed = self
            .parsed
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(cached) = parsed.get(identity) {
            if let Some(document) = cached.document.as_ref().map(Arc::clone) {
                drop(parsed);
                document.check_collection_maxima(limits.sequence_maximum)?;
                return Ok(document);
            }
        }
        let document = if let Some(bundle) = parsed
            .get(identity)
            .and_then(|cached| cached.bundle.as_ref())
            .map(Arc::clone)
        {
            let document = Arc::new(PackageDocument::from_bundle(bundle, limits)?);
            if let Some(cached) = parsed.get_mut(identity) {
                cached.bundle = None;
                cached.document = Some(Arc::clone(&document));
            }
            document
        } else {
            let document = Arc::new(PackageDocument::parse(bytes, limits)?);
            self.record_parse();
            parsed.insert(
                identity.to_owned(),
                CachedPackageDocument {
                    bundle: None,
                    document: Some(Arc::clone(&document)),
                },
            );
            document
        };
        Ok(document)
    }

    /// Appends documents from another input, refusing any duplicate identity.
    pub fn append(&mut self, other: Self) -> Result<(), DuplicatePackageIdentity> {
        if let Some(identity) = other
            .bytes
            .keys()
            .find(|identity| self.bytes.contains_key(*identity))
        {
            return Err(DuplicatePackageIdentity(identity.clone()));
        }
        let parse_count = other.parse_count();
        self.bytes.extend(other.bytes);
        let parsed = other
            .parsed
            .into_inner()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        self.parsed
            .get_mut()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .extend(parsed);
        self.parse_count.fetch_add(parse_count, Ordering::Relaxed);
        Ok(())
    }
}

impl Default for PackageInput {
    fn default() -> Self {
        Self::new()
    }
}

impl std::fmt::Debug for PackageInput {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("PackageInput")
            .field("identities", &self.bytes.keys().collect::<Vec<_>>())
            .finish_non_exhaustive()
    }
}

impl Clone for PackageInput {
    fn clone(&self) -> Self {
        Self {
            bytes: self.bytes.clone(),
            parsed: Mutex::new(
                self.parsed
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .iter()
                    .map(|(key, value)| {
                        (
                            key.clone(),
                            CachedPackageDocument {
                                bundle: value.bundle.as_ref().map(Arc::clone),
                                document: value.document.as_ref().map(Arc::clone),
                            },
                        )
                    })
                    .collect(),
            ),
            parse_count: AtomicUsize::new(self.parse_count()),
        }
    }
}

impl PartialEq for PackageInput {
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes
    }
}

impl Eq for PackageInput {}

impl Deref for PackageInput {
    type Target = BTreeMap<String, Arc<Vec<u8>>>;
    fn deref(&self) -> &Self::Target {
        &self.bytes
    }
}

impl DerefMut for PackageInput {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.parsed
            .get_mut()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clear();
        self.parse_count.store(0, Ordering::Relaxed);
        &mut self.bytes
    }
}

impl<const N: usize> From<[(String, Vec<u8>); N]> for PackageInput {
    fn from(entries: [(String, Vec<u8>); N]) -> Self {
        let mut input = Self::new();
        input.bytes.extend(
            entries
                .into_iter()
                .map(|(identity, bytes)| (identity, Arc::new(bytes))),
        );
        input
    }
}

impl FromIterator<(String, Vec<u8>)> for PackageInput {
    fn from_iter<T: IntoIterator<Item = (String, Vec<u8>)>>(entries: T) -> Self {
        let mut input = Self::new();
        input.bytes.extend(
            entries
                .into_iter()
                .map(|(identity, bytes)| (identity, Arc::new(bytes))),
        );
        input
    }
}

impl IntoIterator for PackageInput {
    type Item = (String, Arc<Vec<u8>>);
    type IntoIter = std::collections::btree_map::IntoIter<String, Arc<Vec<u8>>>;
    fn into_iter(self) -> Self::IntoIter {
        self.bytes.into_iter()
    }
}

impl<'a> IntoIterator for &'a PackageInput {
    type Item = (&'a String, &'a Arc<Vec<u8>>);
    type IntoIter = std::collections::btree_map::Iter<'a, String, Arc<Vec<u8>>>;
    fn into_iter(self) -> Self::IntoIter {
        self.bytes.iter()
    }
}

/// Key each supplied domain package document by the identity it declares.
/// A document that does not read refuses with its own reader refusal; a
/// document with no declared identity refuses `wrong-model-selection`; two
/// documents declaring one identity refuse
/// `invalid_package`/`conflicting-definition` (one domain package per
/// identity). Each document is read here under no byte limit and its parsed
/// representation is reused when a selection admits it under the caller's
/// `intake.input_bytes`.
#[implements("NFR-141-AC-10")]
#[implements("NFR-141-AC-5")]
#[implements("NFR-141-AC-30")]
pub fn package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<PackageInput, ModelRefusal> {
    package_input_shared(documents.into_iter().map(|bytes| Arc::new(bytes.to_vec())))
}

/// Keys shared package-document buffers by their declared identity and
/// retains the parsed representation for admission. Cloning an `Arc` keeps
/// request-owned document bytes alive without copying them into the package
/// input.
#[implements("NFR-141-AC-5")]
#[implements("NFR-141-AC-30")]
pub fn package_input_shared(
    documents: impl IntoIterator<Item = Arc<Vec<u8>>>,
) -> Result<PackageInput, ModelRefusal> {
    let mut input = PackageInput::new();
    let parser_context = fsl_forms::cst::ParserContext::new();
    let mut parsed = Vec::new();
    for bytes in documents {
        if model_unit::looks_like_model_unit(&parser_context, bytes.as_slice()) {
            let compiled = model_unit::compile_model_unit_bytes(&parser_context, bytes.as_slice())?;
            let bundle = parse_bundle(compiled.bytes(), u64::MAX)?;
            check_json_collection_maxima(
                bundle.get("ir").expect("parse_bundle adds the ir envelope"),
                u32::MAX,
            )?;
            if input
                .bytes
                .insert(
                    compiled.identity().to_owned(),
                    Arc::new(compiled.bytes().to_vec()),
                )
                .is_some()
            {
                return Err(ModelRefusal {
                    code: Code::InvalidPackage,
                    cause: ModelRefusalCause::ConflictingPackage {
                        identity: compiled.identity().to_owned(),
                    },
                    detail: format!(
                        "two supplied domain packages declare identity {:?}; one domain package is supplied per identity",
                        compiled.identity()
                    ),
                });
            }
            parsed.push((compiled.identity().to_owned(), bundle));
            continue;
        }
        let (identity, bundle) = package_metadata(bytes.as_slice())?;
        if identity.is_empty() {
            return Err(ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::WrongModelSelection {
                    identity: String::new(),
                    actual_identity: String::new(),
                },
                detail: "a supplied domain package declares no identity".to_owned(),
            });
        }
        if input
            .bytes
            .insert(identity.clone(), Arc::clone(&bytes))
            .is_some()
        {
            return Err(ModelRefusal {
                code: Code::InvalidPackage,
                cause: ModelRefusalCause::ConflictingPackage {
                    identity: identity.clone(),
                },
                detail: format!(
                    "two supplied domain packages declare identity {identity:?}; one domain \
                     package is supplied per identity"
                ),
            });
        }
        parsed.push((identity, bundle));
    }
    for (identity, bundle) in parsed {
        input.cache(identity, bundle);
        input.record_parse();
    }
    Ok(input)
}

/// Parses package-input metadata and retains the same positioned tree until
/// admission constructs its public `serde_json::Value` view.
#[implements("NFR-141-AC-5")]
fn package_metadata(bytes: &[u8]) -> Result<(String, Arc<Json>), ModelRefusal> {
    let bundle = parse_bundle(bytes, u64::MAX)?;
    let ir = bundle.get("ir").expect("parse_bundle adds the ir envelope");
    check_json_collection_maxima(ir, u32::MAX)?;
    let identity = ir
        .get("package")
        .and_then(|package| package.get("identity"))
        .and_then(Json::as_str)
        .unwrap_or_default()
        .to_owned();
    Ok((identity, bundle))
}

/// The package document's own declared `package` member, empty when absent.
fn declared_member(document: &PackageDocument, member: &str) -> String {
    document
        .tree
        .get("package")
        .and_then(|package| package.get(member))
        .and_then(Value::as_str)
        .unwrap_or_default()
        .to_owned()
}

/// FR-154 Intake's admission table: the package input supplies a document
/// under the selected identity (`missing_import`/`missing-selection`), and
/// the document's own declared identity is that identity
/// (`wrong-model-selection`).
///
/// The package bytes are parsed once, here, into the [`PackageDocument`]
/// this returns alongside the admitted selection; [`read_records`] reads
/// that same tree rather than parsing the bytes again.
#[ix_trace_rs::string_edge]
#[implements("NFR-141-AC-30")]
pub fn admit(
    identity: &str,
    packages: &PackageInput,
    limits: IntakeLimits,
) -> Result<(DomainPackageRef, Arc<PackageDocument>), ModelRefusal> {
    // ADR-010 OBS-006 / ADR-013 O-03: the reserved `filament/native`
    // pseudo-package never selects, regardless of what its bytes would
    // otherwise admit -- checked first, because this rejects the selected
    // identity itself rather than anything about the package's bytes.
    if identity == native::RESERVED_IDENTITY {
        return Err(ModelRefusal {
            code: Code::InvalidModelBinding,
            cause: ModelRefusalCause::ReservedPackageIdentity {
                identity: identity.to_owned(),
            },
            detail: format!(
                "domain package selection names identity {identity:?}, the reserved native-reference \
                 pseudo-package -- a native value type resolves only as ValueTypeRef::Native \
                 and never shares a real package's key space"
            ),
        });
    }
    let Some(bytes) = packages.get(identity) else {
        return Err(ModelRefusal {
            code: Code::MissingImport,
            cause: ModelRefusalCause::MissingSelection {
                identity: identity.to_owned(),
            },
            detail: format!(
                "no domain package supplied for identity {identity:?}; supply it with \
                 --model {identity}=<file> on fsl check or in the request's `models` member"
            ),
        });
    };
    let length = bytes.len() as u64;
    if length > limits.input_bytes {
        return Err(input_bytes_exceeded(limits.input_bytes, length));
    }
    let document = packages.parse_once(identity, bytes, limits)?;
    let actual_identity = declared_member(&document, "identity");
    if actual_identity != identity {
        return Err(ModelRefusal {
            code: Code::InvalidModelBinding,
            cause: ModelRefusalCause::WrongModelSelection {
                identity: identity.to_owned(),
                actual_identity: actual_identity.clone(),
            },
            detail: format!(
                "domain package selection names {identity:?} but the package declares {actual_identity:?}"
            ),
        });
    }
    Ok((
        DomainPackageRef {
            identity: identity.to_owned(),
        },
        document,
    ))
}

/// [`admit`] over several identities, additionally refusing a second
/// selection naming an identity already admitted earlier in this same call
/// (`duplicate_selection`/`duplicate-identity`): a package selects at most
/// one domain package per identity.
pub fn admit_selections(
    offered: &[String],
    packages: &PackageInput,
    limits: IntakeLimits,
) -> Result<Vec<(DomainPackageRef, Arc<PackageDocument>)>, ModelRefusal> {
    admit_located(offered, String::as_str, packages, limits)
        .map(|admitted| {
            admitted
                .into_iter()
                .map(|(_, admitted_ref, document)| (admitted_ref, document))
                .collect()
        })
        .map_err(|(_, refusal)| refusal)
}

/// One item [`admit_located`] admitted: the item, its admitted selection
/// and its package document.
pub(crate) type Admitted<'a, T> = (&'a T, DomainPackageRef, Arc<PackageDocument>);

/// [`admit_selections`] over any `offered` items, each naming its
/// identity through `identity_of`: an admitted item comes back with its
/// package document, and a refusal names the item it concerns.
pub(crate) fn admit_located<'a, T>(
    offered: &'a [T],
    identity_of: impl Fn(&T) -> &str,
    packages: &PackageInput,
    limits: IntakeLimits,
) -> Result<Vec<Admitted<'a, T>>, (&'a T, ModelRefusal)> {
    let mut admitted = Vec::with_capacity(offered.len());
    let mut selected: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
    for item in offered {
        let identity = identity_of(item);
        if !selected.insert(identity) {
            return Err((
                item,
                ModelRefusal {
                    code: Code::DuplicateSelection,
                    cause: ModelRefusalCause::DuplicateSelection {
                        identity: identity.to_owned(),
                    },
                    detail: format!(
                        "domain package identity {identity:?} is already selected; a package \
                         selects at most one domain package per identity"
                    ),
                },
            ));
        }
        let (admitted_ref, document) =
            admit(identity, packages, limits).map_err(|refusal| (item, refusal))?;
        admitted.push((item, admitted_ref, document));
    }
    Ok(admitted)
}

// ---------------------------------------------------------------------------
// Declaration identity form (model-complete.md's Identity row; FCD #199 gap
// 2, "the identity form"): a type-definition node's identity is exactly
// `ix://<package identity>/<artifact id>` (one segment past the package); a
// member node's identity is exactly `<owner identity>/<member name>`. FR-154
// admits hyphens in artifact ids, but member names keep their underscore-only
// grammar.
// ---------------------------------------------------------------------------

fn is_artifact_id_segment(text: &str) -> bool {
    let mut chars = text.chars();
    matches!(chars.next(), Some(c) if c.is_ascii_alphabetic())
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-'))
}

fn is_member_name_segment(text: &str) -> bool {
    let mut chars = text.chars();
    matches!(chars.next(), Some(c) if c.is_ascii_alphabetic())
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The single segment past `ix://<package_identity>/`, when `identity` has
/// exactly that form.
#[ix_trace_rs::string_edge]
pub(crate) fn type_identity_segment<'a>(
    package_identity: &str,
    identity: &'a str,
) -> Option<&'a str> {
    let rest = identity
        .strip_prefix("ix://")?
        .strip_prefix(package_identity)?;
    let rest = rest.strip_prefix('/')?;
    (!rest.is_empty() && !rest.contains('/') && is_artifact_id_segment(rest)).then_some(rest)
}

/// The member name past `<owner_identity>/`, when `identity` has exactly
/// that form.
pub(crate) fn member_identity_name<'a>(owner_identity: &str, identity: &'a str) -> Option<&'a str> {
    let rest = identity.strip_prefix(owner_identity)?.strip_prefix('/')?;
    (!rest.is_empty() && !rest.contains('/') && is_member_name_segment(rest)).then_some(rest)
}

// ---------------------------------------------------------------------------
// Per-node reading context: builds FR-154 malformed-declaration/
// declaration-form refusals carrying the node's own identity, source
// artifact and span (`model-complete.md`:74-83), read from the node's own
// `identity`/`origin` -- never a caller-supplied string that could drift
// from what the node itself declares.
// ---------------------------------------------------------------------------

/// The node's own identity, exactly as the wire supplied it, or (when the
/// wire supplies none readable) the dotted path to the node itself -- still
/// a deterministic, human-locatable label, never a fabricated identity.
fn node_identity_label(value: &Value, at: &str) -> String {
    value
        .get("identity")
        .and_then(Value::as_str)
        .map(str::to_owned)
        .unwrap_or_else(|| at.to_owned())
}

/// The node's `origin.source.sourceIdentity`/`startLine`/`startColumn`,
/// mapped onto [`fsl_foundation::source::LocatedSpan`]'s own `{start, end}` shape.
/// FCD's wire (matching its `extraction-frontend::diagnostics::Locus`)
/// carries a start position only -- no byte offset and no end position --
/// so both ends of the mapped span are that same point and its byte offset
/// is `0`, a placeholder FSL does not treat as meaningful. `(None, None)`
/// when the node's origin is `generated`, or is itself absent or not the
/// expected shape.
fn node_span(value: &Value) -> (Option<String>, Option<LocatedSpan>) {
    value.get("origin").map_or((None, None), origin_locus)
}

/// [`node_span`] over the `origin` object itself, as
/// [`crate::model::domain_package::OriginalDeclaration::origin`] retains it.
pub(crate) fn origin_locus(origin: &Value) -> (Option<String>, Option<LocatedSpan>) {
    let Some(source) = origin.get("source") else {
        return (None, None);
    };
    let artifact = source
        .get("sourceIdentity")
        .and_then(Value::as_str)
        .map(str::to_owned);
    let span = match (
        source.get("startLine").and_then(Value::as_u64),
        source.get("startColumn").and_then(Value::as_u64),
    ) {
        (Some(start_line), Some(start_column)) => {
            let position = Position {
                byte: 0,
                line: start_line as usize,
                column: start_column as usize,
            };
            Some(LocatedSpan {
                start: position,
                end: position,
            })
        }
        _ => None,
    };
    (artifact, span)
}

/// Whether a source URI obeys the admitted FCD semantic-identity grammar.
pub fn is_source_identity_uri(value: &str) -> bool {
    agent_ix_semantic_ir::diag::is_semantic_identity(value)
}

/// Validates a parsed [`PackageDocument`] against `agent-ix-semantic-ir`'s
/// own independent reader before [`read_records`] walks a single node. That
/// crate decides `conformance/schema/input-bundle.schema.json` by wrapping
/// the document as `{"ir": <document>}` (`input-bundle.schema.json` requires
/// an `ir` member carrying `semantic-ir.schema.json`) and reports every
/// defect as an RFC 6901 pointer into the wrapped bundle. FR-056-AC-2/FR-056
/// Admission: "a reader-refused document retains every reader diagnostic
/// and admits no declaration" -- so this refuses `malformed-declaration`
/// once per `Severity::Error` diagnostic the reader reports, not only the
/// first, each carrying that diagnostic's own owning declaration as the
/// node (`Located::owner`, the same identity [`agent_ix_semantic_ir::diag::owner_for`]
/// computes) and, when its `locus` names one, the artifact id and span
/// ([`located_span`]), so a shape this reader's own hand-rolled checks miss
/// (an `abstract` that is not a boolean, say) still refuses -- fully, not
/// just its first defect -- rather than being read as a default or having
/// every diagnostic but the first silently dropped (PR #200 review R2-2).
///
/// `agent-ix-semantic-ir` at the pinned rev (`Cargo.toml`)
/// resolves `ix://filament/native/<Name>` at the validator layer
/// (`crates/semantic-ir/src/rules.rs`), against FCD's own closed
/// native-scalar set (`UUID`, `Boolean`, `Integer`, `Decimal`, `String`,
/// `Timestamp`, `Duration`, `Bytes`, `JsonObject`), so
/// `validate_with_semantic_ir` no longer refuses a document merely for
/// naming a native type reference (a rev predating FCD #199/#200 read every
/// such `typeRef` as `agent-ix.semantic-ir.UNRESOLVED_TYPE_REF`, an
/// `Error`-severity diagnostic this validator refused like any other; that
/// is no longer observable at this pin). That does not widen what *this*
/// reader accepts: [`read_value_type_ref`] independently refuses any
/// `<Name>` outside [`NativeValueType`]'s own closed set (FSpec's
/// `type-ref`, R5's ruling -- narrower than FCD's) as
/// `malformed-declaration`, a later, separate refusal from this one.
#[ix_trace_rs::string_edge]
#[implements("FR-056-AC-2")]
fn validate_with_semantic_ir(document: &PackageDocument) -> Result<(), Vec<ModelRefusal>> {
    document.semantic_validation.clone()
}

#[implements("FR-056-AC-2")]
fn compute_semantic_validation(
    document: &PackageDocument,
    diagnostics: Vec<agent_ix_semantic_ir::diag::Located>,
) -> Result<(), Vec<ModelRefusal>> {
    let conflicting_members: Vec<_> = diagnostics
        .iter()
        .filter(|located| located.severity == agent_ix_semantic_ir::diag::Severity::Error)
        .filter_map(|located| {
            duplicate_member_identity_refusal(document, located).map(|refusal| (located, refusal))
        })
        .collect();
    let mut namespace_forms = std::collections::BTreeSet::new();
    let mut decimal_roots = std::collections::BTreeSet::new();
    let refusals: Vec<ModelRefusal> = diagnostics
        .iter()
        .filter(|located| located.severity == agent_ix_semantic_ir::diag::Severity::Error)
        // FR-103: a `modifies`/`creates`/`deletes` frame entry's
        // resolution is FSL's own, strictly finer classification
        // (`resolve_pending_frames`/`resolve_frame_array`), not this
        // validator's own coarser `UNRESOLVED_FRAME_PATH` rule (which
        // cannot distinguish "names no declaration at all" from "names a
        // declaration of the wrong kind", the distinction FR-103-AC-2
        // itself draws). Surfacing it here as a `malformed-declaration`
        // refusal would preempt `resolve_pending_frames` for every frame
        // entry it also flags, so it is filtered out and left entirely to
        // this reader's own per-node classification.
        .filter(|located| located.code != agent_ix_semantic_ir::constructs::UNRESOLVED_FRAME_PATH)
        // FR-208: a transition's `from`, `to`, `trigger` or `guard` naming a
        // state, operation or clause that another machine of the package
        // declares is a phase-3 malformed declaration, not an intake refusal.
        // The validator flags any reference its own type cannot see; the
        // normalizer classifies it against the effective machine.
        .filter(|located| !transition_names_another_machines_member(document, located))
        // Process subtypes may explicitly inherit identityFields from their
        // process supertype. The pinned semantic-IR schema still applies the
        // root-process min-items rule to that wire shape; preserve this one
        // subtype case for FSL's typed process binder and normalizer.
        .filter(|located| !process_subtype_identity_schema_diagnostic(document, located))
        // FR-505 extends value-type/v1 with the exact Rational scalar,
        // constraints and unit member. The pinned shared validator predates
        // those three contract members; FSL's reader below owns their full
        // validation and this filter suppresses only its corresponding
        // closed-vocabulary diagnostics.
        .filter(|located| !rational_value_type_schema_diagnostic(document, located))
        // FR-056's Decimal policy is an FCD extension too. Keep only the
        // validator diagnostics for the member spelling that this reader
        // owns; malformed policies and operands still surface from the
        // shared validator unchanged.
        .filter(|located| !decimal_schema_diagnostic(document, located))
        // The upstream validator also emits generic supertype diagnostics for
        // the exact structural obligations in the table below. The binder
        // retains those edges so normalization emits the full typed FR-082
        // refusal payload, including ordered cycle keys and source loci.
        .filter(|located| !process_subtype_generalization_schema_diagnostic(document, located))
        .filter_map(|located| {
            // Other reader diagnostics on this conflicting member are detail
            // of its one refusal, even if the reader reports them first.
            if let Some((identity, refusal)) = conflicting_members.iter().find(|(identity, _)| {
                identity.pointer.rsplit_once('/').map(|(member, _)| member)
                    == located.pointer.rsplit_once('/').map(|(member, _)| member)
            }) {
                if located.code != agent_ix_semantic_ir::rules::DUPLICATE_IDENTITY {
                    return None;
                }
                let mut refusal = refusal.clone();
                for detail in diagnostics.iter().filter(|detail| {
                    detail.severity == agent_ix_semantic_ir::diag::Severity::Error
                        && detail.code != agent_ix_semantic_ir::rules::DUPLICATE_IDENTITY
                        && detail.pointer.rsplit_once('/').map(|(member, _)| member)
                            == identity.pointer.rsplit_once('/').map(|(member, _)| member)
                }) {
                    refusal.detail.push_str(&format!(
                        "\nagent-ix-semantic-ir refused this document at {} ({}) on {} ({}): {}",
                        semantic_member_path(&detail.pointer),
                        detail.pointer,
                        detail.owner,
                        detail.code,
                        detail.message
                    ));
                }
                return Some(refusal);
            }
            if decimal_policy_cascade(document, located, &mut decimal_roots) {
                return None;
            }
            if let Some(refusal) = missing_option_inner_schema_refusal(document, located) {
                return Some(refusal);
            }
            if let Some(refusal) = option_presence_refusal(document, located) {
                return Some(refusal);
            }
            if let Some(refusal) = business_generalization_refusal(document, located) {
                if let ModelRefusalCause::UnsupportedDeclarationForm { node, .. } = &refusal.cause {
                    if !namespace_forms.insert(node.clone()) {
                        return None;
                    }
                }
                return Some(refusal);
            }
            if let Some(refusal) = missing_reader_reference(document, located) {
                return Some(refusal);
            }
            let node = if located.owner.is_empty() {
                "$".to_owned()
            } else {
                declared_node_for_pointer(
                    document,
                    located
                        .pointer
                        .strip_prefix("/ir")
                        .unwrap_or(&located.pointer),
                )
                .and_then(|node| node.get("identity"))
                .and_then(Value::as_str)
                .unwrap_or(&located.owner)
                .to_owned()
            };
            let (artifact, span) = located_span(located);
            let member = semantic_member_path(&located.pointer);
            let detail = format!(
                "agent-ix-semantic-ir refused this document at {} ({}) on {node} ({}): {}",
                member, located.pointer, located.code, located.message
            );
            Some(malformed_declaration(node, artifact, span, member, detail))
        })
        .collect();
    if refusals.is_empty() {
        Ok(())
    } else {
        Err(refusals)
    }
}

/// The semantic-IR schema reports a missing required Option `inner` at the
/// enclosing type pointer. FR-154-AC-41 owns the more precise member path.
#[ix_trace_rs::string_edge]
fn missing_option_inner_schema_refusal(
    document: &PackageDocument,
    located: &agent_ix_semantic_ir::diag::Located,
) -> Option<ModelRefusal> {
    if located.code != agent_ix_semantic_ir::schema::SCHEMA_VIOLATION {
        return None;
    }
    let pointer = located.pointer.strip_prefix("/ir")?;
    let mut segments = pointer.strip_prefix('/')?.split('/');
    if segments.next()? != "types" {
        return None;
    }
    let type_index = segments.next()?.parse::<usize>().ok()?;
    if segments.next().is_some() {
        return None;
    }
    let option = document.tree.get("types")?.as_array()?.get(type_index)?;
    if option.get("kind")?.as_str()? != "option" || option.get("inner").is_some() {
        return None;
    }
    let node = option.get("identity")?.as_str()?.to_owned();
    let (artifact, span) = located_span(located);
    Some(malformed_declaration(
        node,
        artifact,
        span,
        MemberPath::type_definition().name("inner"),
        format!(
            "TypeDefinition.inner ({}) on {located_node}: missing required option inner",
            located.pointer,
            located_node = option
                .get("identity")
                .and_then(Value::as_str)
                .unwrap_or("<unknown>")
        ),
    ))
}

/// FSpec locates duplicate Option<Option<T>> spelling on the field itself,
/// with the field's own `Field.presence` path.
#[ix_trace_rs::string_edge]
fn option_presence_refusal(
    document: &PackageDocument,
    located: &agent_ix_semantic_ir::diag::Located,
) -> Option<ModelRefusal> {
    if located.code != agent_ix_semantic_ir::rules::INVALID_OPTION_PRESENCE {
        return None;
    }
    let pointer = located.pointer.strip_prefix("/ir")?;
    let mut segments = pointer.strip_prefix('/')?.split('/');
    if segments.next()? != "types" {
        return None;
    }
    let type_index = segments.next()?.parse::<usize>().ok()?;
    if segments.next()? != "fields" {
        return None;
    }
    let field_index = segments.next()?.parse::<usize>().ok()?;
    if segments.next()? != "presence" || segments.next().is_some() {
        return None;
    }
    let field = document
        .tree
        .get("types")?
        .as_array()?
        .get(type_index)?
        .get("fields")?
        .as_array()?
        .get(field_index)?;
    let node = field.get("identity")?.as_str()?.to_owned();
    let (artifact, span) = located_span(located);
    Some(malformed_declaration(
        node,
        artifact,
        span,
        MemberPath::new(MemberRoot::Field).name("presence"),
        format!(
            "Field.presence ({}) on {located_node}: optional presence on an Option<T> field at [1,1] is Option<Option<T>>",
            located.pointer,
            located_node = field
                .get("identity")
                .and_then(Value::as_str)
                .unwrap_or("<unknown>")
        ),
    ))
}

#[ix_trace_rs::string_edge]
fn process_subtype_identity_schema_diagnostic(
    document: &PackageDocument,
    located: &agent_ix_semantic_ir::diag::Located,
) -> bool {
    if located.code != agent_ix_semantic_ir::schema::SCHEMA_VIOLATION {
        return false;
    }
    let Some(rest) = located.pointer.strip_prefix("/ir/types/") else {
        return false;
    };
    let (position, member) = rest.split_once('/').unwrap_or((rest, ""));
    let Some(type_value) = document
        .tree
        .get("types")
        .and_then(Value::as_array)
        .and_then(|types| {
            position
                .parse::<usize>()
                .ok()
                .and_then(|index| types.get(index))
        })
    else {
        return false;
    };
    let Ok(kind) = NodeCtx::new(type_value, "$").kind_key() else {
        return false;
    };
    let Ok(meanings) = meaning_index(&document.tree) else {
        return false;
    };
    if meanings
        .get(&(kind.0.to_owned(), kind.1.to_owned()))
        .map(String::as_str)
        != Some(meaning::PROCESS)
    {
        return false;
    }
    let has_supertype = type_value
        .get("supertypes")
        .and_then(Value::as_array)
        .is_some_and(|supertypes| !supertypes.is_empty());
    if !has_supertype {
        return false;
    }
    let empty_identity = member == "identityFields"
        && type_value
            .get("identityFields")
            .and_then(Value::as_array)
            .is_some_and(Vec::is_empty);
    let has_process_member_shape = type_value.get("operations").is_some_and(Value::is_array)
        && type_value
            .get("steps")
            .and_then(Value::as_array)
            .is_some_and(|steps| !steps.is_empty() && steps.iter().all(Value::is_object));
    let required_root_members = [
        "identity",
        "displayName",
        "kind",
        "roles",
        "origin",
        "constraints",
        "extensions",
        "unknownPolicy",
    ];
    let known_type_members = [
        "identity",
        "displayName",
        "kind",
        "roles",
        "origin",
        "constraints",
        "extensions",
        "unknownPolicy",
        "scalar",
        "fields",
        "variants",
        "target",
        "items",
        "values",
        "relationships",
        "operations",
        "clauses",
        "supertypes",
        "abstract",
        "identityFields",
        "owner",
        "members",
        "occurrenceField",
        "states",
        "transitions",
        "steps",
        "persists",
        "vocabulary",
        "direction",
        "interfaceType",
        "multiplicity",
        "declaredType",
        "flowDirection",
        "sourceEnd",
        "targetEnd",
        "sourceElement",
        "targetElement",
        "featureOrder",
    ];
    let has_root_shape = type_value.as_object().is_some_and(|object| {
        required_root_members
            .iter()
            .all(|member| object.contains_key(*member))
            && object
                .keys()
                .all(|member| known_type_members.contains(&member.as_str()))
    });
    let missing_identity = member.is_empty()
        && !type_value.get("identityFields").is_some()
        && has_process_member_shape
        && has_root_shape;
    empty_identity || missing_identity
}

/// Whether a shared semantic-IR schema diagnostic is exactly one of the
/// value-type/v1 Rational fields and constraint keywords defined by FR-505.
/// All operand, identity, unit-reference and cross-node diagnostics remain
/// owned by the shared validator or FSL's ordinary typed reader.
#[ix_trace_rs::string_edge]
fn rational_value_type_schema_diagnostic(
    document: &PackageDocument,
    located: &agent_ix_semantic_ir::diag::Located,
) -> bool {
    if located.code != agent_ix_semantic_ir::schema::SCHEMA_VIOLATION {
        return false;
    }
    let Some(rest) = located.pointer.strip_prefix("/ir/types/") else {
        return false;
    };
    let mut segments = rest.split('/');
    let Some(position) = segments.next().and_then(|text| text.parse::<usize>().ok()) else {
        return false;
    };
    let Some(member) = segments.next() else {
        return false;
    };
    let Some(type_value) = document
        .tree
        .get("types")
        .and_then(Value::as_array)
        .and_then(|types| types.get(position))
    else {
        return false;
    };
    if type_value.get("scalar").and_then(Value::as_str) != Some("rational") {
        return false;
    }
    let Ok(kind) = NodeCtx::new(type_value, "$").kind_key() else {
        return false;
    };
    let Ok(meanings) = meaning_index(&document.tree) else {
        return false;
    };
    if meanings
        .get(&(kind.0.to_owned(), kind.1.to_owned()))
        .map(String::as_str)
        != Some(meaning::VALUE_TYPE)
    {
        return false;
    }
    match member {
        "scalar" | "unit" => true,
        "constraints" => segments
            .next()
            .and_then(|index| index.parse::<usize>().ok())
            .and_then(|index| {
                type_value
                    .get("constraints")
                    .and_then(Value::as_array)
                    .and_then(|constraints| constraints.get(index))
            })
            .and_then(|constraint| constraint.get("keyword"))
            .and_then(Value::as_str)
            .is_some_and(|keyword| {
                [
                    "minNumerator",
                    "maxNumerator",
                    "minDenominator",
                    "maxDenominator",
                ]
                .contains(&keyword)
            }),
        _ => false,
    }
}

/// The Decimal declaration without a policy that a type reference reaches:
/// the first node of its alias chain that is a policy-less `decimal` scalar
/// or a policy-less alias of native Decimal. `None` when the chain carries a
/// policy, or ends anywhere else.
#[ix_trace_rs::string_edge]
fn policy_less_decimal_root<'t>(types: &'t [Value], reference: &str) -> Option<&'t str> {
    let mut current = reference;
    for _ in 0..=types.len() {
        let node = types
            .iter()
            .find(|node| node.get("identity").and_then(Value::as_str) == Some(current))?;
        if node.get("decimal").is_some() {
            return None;
        }
        let identity = node.get("identity").and_then(Value::as_str)?;
        if node.get("scalar").and_then(Value::as_str) == Some("decimal") {
            return Some(identity);
        }
        if node.get("kind").and_then(Value::as_str) != Some("alias") {
            return None;
        }
        let target = node.get("target").and_then(Value::as_str)?;
        if target == "ix://filament/native/Decimal" {
            return Some(identity);
        }
        current = target;
    }
    None
}

/// Whether `reference` reaches native Decimal through a value type bound to it
/// by `target`, with no policy on the way. Such a value type is an untyped
/// native alias, not a Decimal walk that lacks its policy.
#[ix_trace_rs::string_edge]
fn reaches_target_bound_decimal(types: &[Value], reference: &str) -> bool {
    let mut current = reference;
    for _ in 0..=types.len() {
        let Some(node) = types
            .iter()
            .find(|node| node.get("identity").and_then(Value::as_str) == Some(current))
        else {
            return false;
        };
        if node.get("decimal").is_some() {
            return false;
        }
        let Some(target) = node.get("target").and_then(Value::as_str) else {
            return false;
        };
        if target == "ix://filament/native/Decimal" {
            return node.get("kind").and_then(Value::as_str) != Some("alias");
        }
        current = target;
    }
    false
}

/// Whether `located` is a consequence of a Decimal declaration that lacks its
/// policy, for which another diagnostic already stands: the validator walks
/// every field, parameter, result, alias and bound that reaches the
/// declaration and reports each, so one missing policy would otherwise refuse
/// once per use. The first `DECIMAL_POLICY_MISSING` of each root is kept
/// (`roots` records them), and an `INVALID_OPERAND` on a bound of a
/// policy-less declaration, which has no scale to read it at, is dropped.
#[ix_trace_rs::string_edge]
fn decimal_policy_cascade(
    document: &PackageDocument,
    located: &agent_ix_semantic_ir::diag::Located,
    roots: &mut std::collections::BTreeSet<String>,
) -> bool {
    let missing = located.code == agent_ix_semantic_ir::rules::DECIMAL_POLICY_MISSING;
    if !missing && located.code != agent_ix_semantic_ir::rules::INVALID_OPERAND {
        return false;
    }
    let Some(types) = document.tree.get("types").and_then(Value::as_array) else {
        return false;
    };
    let Some(rest) = located.pointer.strip_prefix("/ir/types/") else {
        return false;
    };
    let mut segments = rest.split('/');
    let Some(node) = segments
        .next()
        .and_then(|position| position.parse::<usize>().ok())
        .and_then(|position| types.get(position))
    else {
        return false;
    };
    let Some(identity) = node.get("identity").and_then(Value::as_str) else {
        return false;
    };
    // The reference the diagnostic's position carries: a member's, a
    // parameter's or a result's `typeRef`, else the node's own walk.
    let mut position = node;
    for segment in segments {
        if matches!(segment, "constraints" | "target") {
            break;
        }
        let next = match segment.parse::<usize>() {
            Ok(index) => position.get(index),
            Err(_) => position.get(segment),
        };
        let Some(next) = next else {
            break;
        };
        position = next;
    }
    let reference = position
        .get("typeRef")
        .and_then(Value::as_str)
        .filter(|_| !std::ptr::eq(position, node))
        .unwrap_or(identity);
    let root = policy_less_decimal_root(types, reference);
    if !missing {
        return root.is_some();
    }
    if reaches_target_bound_decimal(types, reference) {
        return true;
    }
    !roots.insert(root.map_or_else(|| located.pointer.clone(), str::to_owned))
}

/// Whether a shared schema diagnostic is one of the Decimal schema members
/// whose semantic interpretation belongs to FR-056's Decimal reader.
#[ix_trace_rs::string_edge]
fn decimal_schema_diagnostic(
    document: &PackageDocument,
    located: &agent_ix_semantic_ir::diag::Located,
) -> bool {
    if located.code != agent_ix_semantic_ir::schema::SCHEMA_VIOLATION {
        return false;
    }
    let Some(rest) = located.pointer.strip_prefix("/ir/types/") else {
        return false;
    };
    let mut segments = rest.split('/');
    let Some(position) = segments.next().and_then(|text| text.parse::<usize>().ok()) else {
        return false;
    };
    let member = segments.next();
    let Some(type_value) = document
        .tree
        .get("types")
        .and_then(Value::as_array)
        .and_then(|types| types.get(position))
    else {
        return false;
    };
    let is_decimal_value_type = type_value.get("scalar").and_then(Value::as_str) == Some("decimal");
    let is_decimal_alias = type_value.get("kind").and_then(Value::as_str) == Some("alias")
        && type_value.get("target").and_then(Value::as_str) == Some("ix://filament/native/Decimal");
    if !is_decimal_value_type && !is_decimal_alias {
        return false;
    }
    let Some(policy) = type_value.get("decimal").and_then(Value::as_object) else {
        return false;
    };
    let Some(precision) = policy.get("precision").and_then(Value::as_u64) else {
        return false;
    };
    let Some(scale) = policy.get("scale").and_then(Value::as_u64) else {
        return false;
    };
    if !(1..=38).contains(&precision) || scale > precision {
        return false;
    }
    // The validator reports an unadmitted `unit` at the type itself; a
    // Decimal's unit is the reader's own refusal.
    let Some(member) = member else {
        return type_value.get("unit").is_some()
            && located.message == "the member unit is not one this schema admits";
    };
    match member {
        "scalar" | "unit" => segments.next().is_none(),
        // A policy member beyond `precision` and `scale` stays the
        // validator's refusal.
        "decimal" => segments.next().is_none() && policy.len() == 2,
        "constraints" => {
            let Some(index) = segments.next().and_then(|text| text.parse::<usize>().ok()) else {
                return false;
            };
            let is_decimal_keyword = type_value
                .get("constraints")
                .and_then(Value::as_array)
                .and_then(|constraints| constraints.get(index))
                .and_then(|constraint| constraint.get("keyword"))
                .is_some();
            is_decimal_keyword && segments.next() == Some("keyword") && segments.next().is_none()
        }
        _ => false,
    }
}

#[ix_trace_rs::string_edge]
fn process_subtype_generalization_schema_diagnostic(
    document: &PackageDocument,
    located: &agent_ix_semantic_ir::diag::Located,
) -> bool {
    use agent_ix_semantic_ir::constructs::{
        CONSTRUCT_TARGET_KIND, SUPERTYPE_CYCLE, UNRESOLVED_FEATURE_REF,
    };
    #[derive(Clone, Copy, Debug)]
    enum Member {
        Supertypes,
        OperationRedefines,
    }
    const ROWS: &[(&str, &str, Member)] = &[
        (CONSTRUCT_TARGET_KIND, meaning::PROCESS, Member::Supertypes),
        (SUPERTYPE_CYCLE, meaning::PROCESS, Member::Supertypes),
        (
            SUPERTYPE_CYCLE,
            meaning::RECORD_VALUE_TYPE,
            Member::Supertypes,
        ),
        (SUPERTYPE_CYCLE, meaning::EVENT_TYPE, Member::Supertypes),
        (SUPERTYPE_CYCLE, meaning::STATE_MACHINE, Member::Supertypes),
        (SUPERTYPE_CYCLE, meaning::OBJECT_TYPE, Member::Supertypes),
        (
            UNRESOLVED_FEATURE_REF,
            meaning::OBJECT_TYPE,
            Member::OperationRedefines,
        ),
    ];
    let Some(rest) = located.pointer.strip_prefix("/ir/types/") else {
        return false;
    };
    let Some((position, member)) = rest.split_once('/') else {
        return false;
    };
    let Some(type_value) = document
        .tree
        .get("types")
        .and_then(Value::as_array)
        .and_then(|types| {
            position
                .parse::<usize>()
                .ok()
                .and_then(|index| types.get(index))
        })
    else {
        return false;
    };
    let Ok(kind) = NodeCtx::new(type_value, "$").kind_key() else {
        return false;
    };
    let Ok(meanings) = meaning_index(&document.tree) else {
        return false;
    };
    let Some(resolved) = meanings.get(&(kind.0.to_owned(), kind.1.to_owned())) else {
        return false;
    };
    ROWS.iter().any(|(code, meaning, obligation)| {
        if located.code != *code || resolved.as_str() != *meaning {
            return false;
        }
        match obligation {
            Member::Supertypes => {
                (member == "supertypes"
                    && type_value
                        .get("supertypes")
                        .and_then(Value::as_array)
                        .is_some())
                    || member.strip_prefix("supertypes/").is_some_and(|index| {
                        index.parse::<usize>().ok().is_some_and(|index| {
                            type_value
                                .get("supertypes")
                                .and_then(Value::as_array)
                                .and_then(|types| types.get(index))
                                .is_some()
                        })
                    })
            }
            Member::OperationRedefines => {
                let Some(operation) = member.strip_prefix("operations/") else {
                    return false;
                };
                let Some((operation_index, "redefines")) = operation.split_once('/') else {
                    return false;
                };
                let Some(target) = operation_index
                    .parse::<usize>()
                    .ok()
                    .and_then(|index| type_value.get("operations")?.as_array()?.get(index))
                    .and_then(|operation| operation.get("redefines"))
                    .and_then(Value::as_str)
                else {
                    return false;
                };
                document
                    .tree
                    .get("types")
                    .and_then(Value::as_array)
                    .is_some_and(|types| {
                        types
                            .iter()
                            .filter_map(|ty| ty.get("operations").and_then(Value::as_array))
                            .flatten()
                            .any(|operation| {
                                operation.get("identity").and_then(Value::as_str) == Some(target)
                            })
                    })
            }
        }
    })
}

/// FSpec FR-142-AC-20 and TC-187 U35: a selected package's second dimension
/// row repeating an earlier identity is a conflicting binding at the later
/// `Dimension.identity`. The semantic-IR reader reports it at
/// `/ir/dimensions/<n>/identity`.
#[implements("FSpec-FR-142-AC-20")]
#[ix_trace_rs::string_edge]
fn duplicate_dimension_identity_refusal<'a>(
    document: &PackageDocument,
    mut segments: impl Iterator<Item = &'a str>,
) -> Option<ModelRefusal> {
    let position = segments.next()?.parse::<usize>().ok()?;
    if segments.next()? != "identity" || segments.next().is_some() {
        return None;
    }
    let row = document.tree.get("dimensions")?.as_array()?.get(position)?;
    let identity = row.get("identity")?.as_str()?;
    let package = document.tree.get("package")?.get("identity")?.as_str()?;
    Some(ModelRefusal {
        code: Code::InvalidModelBinding,
        cause: ModelRefusalCause::ConflictingBinding {
            key: declaration_key(package, identity),
            member: Some(MemberPath::new(MemberRoot::Dimension).name("identity")),
        },
        detail: format!(
            "$.dimensions[{position}].identity: duplicate dimension identity {identity:?}"
        ),
    })
}

/// FR-208 and FR-154 own duplicate step, state, transition, clause, field,
/// operation, parameter and variant case identities. The semantic-IR reader
/// reports each as its package-wide `DUPLICATE_IDENTITY` schema diagnostic
/// before FSL's binders run; retain the source pointer but classify the
/// selected member using FSL's typed refusal cause. Steps require a process
/// owner, states and transitions a state machine, and a clause, field,
/// operation, parameter or variant case is accepted on an owner of any meaning.
#[ix_trace_rs::string_edge]
fn duplicate_member_identity_refusal(
    document: &PackageDocument,
    located: &agent_ix_semantic_ir::diag::Located,
) -> Option<ModelRefusal> {
    if located.code != agent_ix_semantic_ir::rules::DUPLICATE_IDENTITY {
        return None;
    }
    let pointer = located.pointer.strip_prefix("/ir")?;
    let mut segments = pointer.strip_prefix('/')?.split('/');
    match segments.next()? {
        "types" => {}
        "dimensions" => return duplicate_dimension_identity_refusal(document, segments),
        _ => return None,
    }
    let type_position = segments.next()?.parse::<usize>().ok()?;
    // FR-208-AC-5: a state machine's duplicate state or transition identity
    // is a conflicting binding, as a process's duplicate step is (AC-6).
    // A clause named like an operation of its owner (or like any earlier
    // declaration) is reported by the reader at `/clauses/j/identity`; a
    // clause belongs to any owning meaning, so none is required.
    let (member, expected_meaning) = match segments.next()? {
        "steps" => ("steps", Some(meaning::PROCESS)),
        "states" => ("states", Some(meaning::STATE_MACHINE)),
        "transitions" => ("transitions", Some(meaning::STATE_MACHINE)),
        "clauses" => ("clauses", None),
        // FR-154: two fields, two operations, a field and an operation, two
        // parameters of one operation, or two variant cases of one owner that
        // share one identity are the same conflicting binding.
        "fields" => ("fields", None),
        "operations" => ("operations", None),
        "variants" => ("variants", None),
        _ => return None,
    };
    let member_position = segments.next()?.parse::<usize>().ok()?;
    // A parameter nests under its operation: `operations/k/params/s/identity`.
    let mut path = MemberPath::type_definition()
        .name(member)
        .index(member_position);
    let mut slot = segments.next()?;
    let mut parameter_position = None;
    if member == "operations" && slot == "params" {
        let position = segments.next()?.parse::<usize>().ok()?;
        path = path.name("params").index(position);
        parameter_position = Some(position);
        slot = segments.next()?;
    }
    if slot != "identity" || segments.next().is_some() {
        return None;
    }

    let types = document.tree.get("types")?.as_array()?;
    let owner = types.get(type_position)?;
    let owner_identity = owner.get("identity")?.as_str()?;
    let kind = owner.get("kind")?;
    let kind_key = (
        kind.get("module")?.as_str()?.to_owned(),
        kind.get("name")?.as_str()?.to_owned(),
    );
    if let Some(expected) = expected_meaning {
        if meaning_index(&document.tree).ok()?.get(&kind_key)? != expected {
            return None;
        }
    }
    let node = owner.get(member)?.as_array()?.get(member_position)?;
    let node = match parameter_position {
        Some(position) => node.get("params")?.as_array()?.get(position)?,
        None => node,
    };
    let member_identity = node.get("identity")?.as_str()?;
    let package = document.tree.get("package")?.get("identity")?.as_str()?;
    let source_member = semantic_member_path(&located.pointer);
    Some(ModelRefusal {
        code: Code::InvalidModelBinding,
        cause: ModelRefusalCause::ConflictingBinding {
            // A process step names the process (TC-235 M07 run 3); every
            // other member names the identity it shares (FR-154).
            key: if member == "steps" {
                declaration_key(package, owner_identity)
            } else {
                declaration_key(package, member_identity)
            },
            member: Some(path),
        },
        detail: format!(
            "{source_member} ({}) on {owner_identity} ({}): duplicate {member} identity {member_identity:?}",
            located.pointer, located.code
        ),
    })
}

/// Identify the package graph namespace addressed by an unresolved edge.
/// FCD's diagnostic constants for these edges are private, so classify them
/// from the exact member path and whether the selected package has the target.
#[implements("FR-056-AC-5")]
#[ix_trace_rs::string_edge]
fn missing_graph_reference_kind(document: &PackageDocument, pointer: &str) -> Option<&'static str> {
    let mut segments = pointer.strip_prefix('/')?.split('/');
    let collection = segments.next()?;
    segments.next()?.parse::<usize>().ok()?;
    let kind = match collection {
        "dimensions" => {
            if segments.next()? != "terms" {
                return None;
            }
            segments.next()?.parse::<usize>().ok()?;
            (segments.next()? == "dimension" && segments.next().is_none()).then_some("dimension")
        }
        "units" => match segments.next()? {
            "dimension" if segments.next().is_none() => Some("dimension"),
            "target" if segments.next().is_none() => Some("unit"),
            _ => None,
        },
        _ => None,
    }?;
    let reference = document.tree.pointer(pointer)?.as_str()?;
    let package = document.tree.get("package")?.get("identity")?.as_str()?;
    package_graph_identity_segment(package, kind, reference)?;
    let target_collection = if kind == "dimension" {
        "dimensions"
    } else {
        "units"
    };
    let target_is_declared = document
        .tree
        .get(target_collection)?
        .as_array()?
        .iter()
        .any(|node| node.get("identity").and_then(Value::as_str) == Some(reference));
    (!target_is_declared).then_some(kind)
}

/// The one identity segment after a selected package's dimension or unit
/// namespace.
#[implements("FR-056-AC-5")]
#[ix_trace_rs::string_edge]
fn package_graph_identity_segment<'a>(
    package_identity: &str,
    namespace: &str,
    identity: &'a str,
) -> Option<&'a str> {
    let rest = identity
        .strip_prefix("ix://")?
        .strip_prefix(package_identity)?
        .strip_prefix('/')?;
    let (actual_namespace, name) = rest.split_once('/')?;
    (actual_namespace == namespace
        && !name.is_empty()
        && !name.contains('/')
        && is_artifact_id_segment(name))
    .then_some(name)
}

/// Resolve the owning dimension or unit for one of the graph-reference
/// pointers recognized above. Those declarations live beside `types` in the
/// package document, so `declared_node_for_pointer` cannot resolve them.
#[implements("FR-056-AC-5")]
fn graph_reference_owner<'a>(document: &'a PackageDocument, pointer: &str) -> Option<&'a Value> {
    let mut segments = pointer.strip_prefix('/')?.split('/');
    let collection = segments.next()?;
    let position = segments.next()?.parse::<usize>().ok()?;
    if !matches!(collection, "dimensions" | "units") {
        return None;
    }
    document.tree.get(collection)?.as_array()?.get(position)
}

#[ix_trace_rs::string_edge]
#[implements("FR-056-AC-5")]
#[implements("FR-103-AC-13")]
fn missing_reader_reference(
    document: &PackageDocument,
    located: &agent_ix_semantic_ir::diag::Located,
) -> Option<ModelRefusal> {
    let pointer = located.pointer.strip_prefix("/ir")?;
    let mut members = pointer.rsplit('/');
    let member = members.next()?;
    let transition_member = if member.bytes().all(|byte| byte.is_ascii_digit()) {
        members.next()?
    } else {
        member
    };
    let transition_reference = pointer.contains("/transitions/")
        && matches!(
            transition_member,
            "from" | "to" | "trigger" | "guard" | "emits"
        )
        && (located.code == agent_ix_semantic_ir::constructs::UNRESOLVED_CONSTRUCT_REF
            || located.code == agent_ix_semantic_ir::rules::DANGLING_CLAUSE_REF);
    let process_step_reference = pointer.contains("/steps/")
        && matches!(transition_member, "consumes" | "emits")
        && located.code == agent_ix_semantic_ir::constructs::UNRESOLVED_CONSTRUCT_REF;
    let operation_clause_reference = pointer.contains("/operations/")
        && matches!(transition_member, "pre" | "post")
        && located.code == agent_ix_semantic_ir::rules::DANGLING_CLAUSE_REF;
    // FR-208-AC-4, -7 and -8: an occurrence field, a `persists` entry or a
    // namespace member naming nothing is a missing name, carried at that
    // member's own pointer on the type.
    let occurrence_reference = pointer.starts_with("/types/")
        && matches!(
            transition_member,
            "occurrenceField" | "persists" | "members"
        )
        && located.code == agent_ix_semantic_ir::constructs::UNRESOLVED_CONSTRUCT_REF;
    let graph_reference_kind = missing_graph_reference_kind(document, pointer);
    if !transition_reference
        && !process_step_reference
        && !operation_clause_reference
        && !occurrence_reference
        && graph_reference_kind.is_none()
        && located.code != agent_ix_semantic_ir::rules::UNRESOLVED_RELATIONSHIP_TARGET
        && located.code != agent_ix_semantic_ir::rules::UNRESOLVED_TYPE_REF
        && located.code != agent_ix_semantic_ir::rules::UNRESOLVED_OPTION_INNER
    {
        return None;
    }
    let reference = document.tree.pointer(pointer)?.as_str()?;
    // An occurrence field that is declared, but is a field of no ancestor, is
    // a malformed binding (TC-235 M18 run 3), not a missing name.
    if transition_member == "occurrenceField" && document_declares(&document.tree, reference) {
        return None;
    }
    // FCD reuses UNRESOLVED_TYPE_REF for references to an existing node of
    // the wrong value kind (for example, `reference` targeting Option<T>).
    // Such a target is malformed, not a missing declaration.
    if located.code == agent_ix_semantic_ir::rules::UNRESOLVED_TYPE_REF
        && document_declares(&document.tree, reference)
    {
        return None;
    }
    let package = document.tree.get("package")?.get("identity")?.as_str()?;
    // A malformed native or foreign identity is not a missing declaration
    // of this selected package.
    if let Some(kind) = graph_reference_kind {
        package_graph_identity_segment(package, kind, reference)?;
    } else if !transition_reference
        && !operation_clause_reference
        && transition_member != "occurrenceField"
    {
        type_identity_segment(package, reference)?;
    }
    if process_step_reference {
        let mut segments = pointer.strip_prefix('/')?.split('/');
        if segments.next()? != "types" {
            return None;
        }
        let position = segments.next()?.parse::<usize>().ok()?;
        let process = document.tree.get("types")?.as_array()?.get(position)?;
        let process_identity = process.get("identity")?.as_str()?;
        let step = declared_node_for_pointer(document, pointer)?;
        let step_identity = step
            .get("identity")
            .and_then(Value::as_str)
            .unwrap_or(process_identity);
        let member = semantic_member_path(&located.pointer);
        return Some(ModelRefusal {
            code: Code::MissingDeclaration,
            cause: ModelRefusalCause::IntakeMissingDeclaration {
                node: process_identity.to_owned(),
                reference: reference.to_owned(),
                origin: step.get("origin").cloned().unwrap_or(Value::Null),
                path: pointer.parse().ok()?,
                member: member.clone(),
            },
            detail: format!(
                "{member} ({pointer}) on {step_identity}: {reference:?} names no event type of this domain package"
            ),
        });
    }
    let owner = if graph_reference_kind.is_some() {
        graph_reference_owner(document, pointer)?
    } else {
        declared_node_for_pointer(document, pointer)?
    };
    let origin = owner.get("origin")?.clone();
    // TC-235 M05/M06: a transition's unresolved `from`, `to`, `trigger`,
    // `guard` or `emits` names the state machine, not the transition node.
    let node = if operation_clause_reference || transition_reference {
        let position = pointer
            .strip_prefix("/types/")?
            .split('/')
            .next()?
            .parse::<usize>()
            .ok()?;
        document
            .tree
            .get("types")?
            .as_array()?
            .get(position)?
            .get("identity")?
            .as_str()?
    } else {
        owner.get("identity")?.as_str()?
    };
    let source_member = semantic_member_path(&located.pointer);
    // A guard names a clause by its authored id; the absent declaration is
    // that clause of the machine (TC-235 M05: `OrderLifecycle/Unknown`).
    let reference =
        if operation_clause_reference || (transition_reference && transition_member == "guard") {
            format!("{node}/{reference}")
        } else {
            reference.to_owned()
        };
    Some(ModelRefusal {
        code: Code::MissingDeclaration,
        cause: ModelRefusalCause::IntakeMissingDeclaration {
            node: node.to_owned(),
            reference: reference.clone(),
            origin,
            path: pointer.parse().ok()?,
            member: source_member.clone(),
        },
        detail: format!(
            "{source_member} ({pointer}) on {node}: {reference:?} names no declaration of this domain package"
        ),
    })
}

/// Whether a validator diagnostic is a transition `from`/`to`/`trigger`/
/// `guard` that names a state, operation or clause declared by some type of
/// the document (FR-208: classified in phase 3, not at intake).
#[ix_trace_rs::string_edge]
fn transition_names_another_machines_member(
    document: &PackageDocument,
    located: &agent_ix_semantic_ir::diag::Located,
) -> bool {
    let Some(pointer) = located.pointer.strip_prefix("/ir") else {
        return false;
    };
    let Some((owner, member)) = pointer.rsplit_once('/') else {
        return false;
    };
    if !owner.contains("/transitions/") {
        return false;
    }
    let Some(reference) = document.tree.pointer(pointer).and_then(Value::as_str) else {
        return false;
    };
    let declared_by_a_type = |collection: &str, field: &str| {
        document
            .tree
            .get("types")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            // FR-208: only a state machine's own members count; a machine
            // declares `transitions`, an object type does not.
            .filter(|declaration| declaration.get("transitions").is_some_and(Value::is_array))
            .filter_map(|declaration| declaration.get(collection)?.as_array())
            .flatten()
            .any(|entry| entry.get(field).and_then(Value::as_str) == Some(reference))
    };
    match (member, located.code) {
        ("from" | "to", code)
            if code == agent_ix_semantic_ir::constructs::UNRESOLVED_CONSTRUCT_REF =>
        {
            declared_by_a_type("states", "identity")
        }
        ("trigger", code) if code == agent_ix_semantic_ir::constructs::UNRESOLVED_CONSTRUCT_REF => {
            declared_by_a_type("operations", "identity")
        }
        ("guard", code) if code == agent_ix_semantic_ir::rules::DANGLING_CLAUSE_REF => {
            declared_by_a_type("clauses", "clauseId")
        }
        _ => false,
    }
}

/// Whether any node of the document declares `identity`.
#[ix_trace_rs::string_edge]
fn document_declares(value: &Value, identity: &str) -> bool {
    let Ok(declared) = fold(&mut Declares { identity }, (value, false));
    declared
}

/// The walk of [`document_declares`] on the heap stack of [`fold`]: a node is
/// a value and whether it is the value of an object's `identity` member, in
/// which case a string equal to `identity` declares it. Members and items are
/// entered in document order and the first declaration ends the walk.
struct Declares<'a> {
    identity: &'a str,
}

impl<'a> Fold for Declares<'a> {
    type Node = (&'a Value, bool);
    type Frame = ();
    type Out = bool;
    type Err = Infallible;

    fn enter(
        &mut self,
        (value, named): (&'a Value, bool),
        kids: &mut Kids<'_, '_, (&'a Value, bool)>,
    ) -> Result<Entered<(), bool>, Infallible> {
        if named && value.as_str() == Some(self.identity) {
            return Ok(Entered::Done(true));
        }
        match value {
            Value::Object(object) => {
                kids.extend(object.iter().map(|(key, child)| (child, key == "identity")));
            }
            Value::Array(items) => kids.extend(items.iter().map(|item| (item, false))),
            _ => return Ok(Entered::Done(false)),
        }
        Ok(Entered::Open(()))
    }

    fn after_child(&mut self, (): &mut (), declared: &bool) -> Result<Flow, Infallible> {
        Ok(if *declared {
            Flow::Skip
        } else {
            Flow::Continue
        })
    }

    fn exit(&mut self, (): (), kids: &mut [bool]) -> Result<bool, Infallible> {
        Ok(kids.iter().any(|declared| *declared))
    }
}

/// Keep the source document's canonical member path in the diagnostic while
/// retaining the reader's raw JSON pointer as evidence of where it refused.
#[ix_trace_rs::string_edge]
/// A pointer outside `types`/`populations`/`constructs` names its member
/// under the package document (`$.package.identity`), never the bare root.
fn semantic_member_path(pointer: &str) -> MemberPath {
    let pointer = pointer.strip_prefix("/ir").unwrap_or(pointer);
    let parts: Vec<&str> = pointer.split('/').filter(|part| !part.is_empty()).collect();
    let extend = |mut path: MemberPath, parts: &[&str]| {
        for part in parts {
            path = match part.parse::<usize>() {
                Ok(index) => path.index(index),
                Err(_) if *part == "identity_fields" => path.name("identityFields"),
                Err(_) => path.name(*part),
            };
        }
        path
    };
    match parts.as_slice() {
        ["types", _, rest @ ..] => extend(MemberPath::type_definition(), rest).operation_contract(),
        ["populations", _, rest @ ..] => {
            extend(MemberPath::new(MemberRoot::PopulationDefinition), rest)
        }
        // The spec spells the construct's meaning `constructs[].meaning`.
        ["constructs", _, "construct", "meaning"] => {
            MemberPath::new(MemberRoot::Constructs).name("meaning")
        }
        ["constructs", _, rest @ ..] => extend(MemberPath::new(MemberRoot::Constructs), rest),
        // The package root itself (`/ir`) is the root member.
        other => extend(MemberPath::new(MemberRoot::Package), other),
    }
}

#[ix_trace_rs::string_edge]
fn declared_node_for_pointer<'a>(
    document: &'a PackageDocument,
    pointer: &str,
) -> Option<&'a Value> {
    let mut segments = pointer.strip_prefix('/')?.split('/');
    let collection = segments.next()?;
    let position = segments.next()?;
    if !matches!(collection, "types" | "populations") {
        if collection == "constructs" && pointer.contains("/construct/meaning") {
            let construct = document
                .tree
                .get("constructs")?
                .as_array()?
                .get(position.parse::<usize>().ok()?)?;
            let kind = construct.get("kind")?;
            let module = kind.get("module")?.as_str()?;
            let name = kind.get("name")?.as_str()?;
            return document
                .tree
                .get("types")?
                .as_array()?
                .iter()
                .find(|type_value| {
                    type_value
                        .get("kind")
                        .and_then(|kind| kind.get("module"))
                        .and_then(Value::as_str)
                        == Some(module)
                        && type_value
                            .get("kind")
                            .and_then(|kind| kind.get("name"))
                            .and_then(Value::as_str)
                            == Some(name)
                });
        }
        return None;
    }
    let declaration = document
        .tree
        .get(collection)?
        .as_array()?
        .get(position.parse::<usize>().ok()?)?;
    // The deepest object on the pointer path that carries its own
    // `identity` is the reader diagnostic's IR node (FR-056): a field,
    // operation, parameter, relationship, transition or step, and the
    // owning declaration only when no member on the path has one. A pointer
    // that ends at a whole collection names no single node.
    let mut remaining = segments.peekable();
    remaining.peek()?;
    let mut current = declaration;
    let mut node = declaration;
    for segment in remaining {
        let next = match current {
            Value::Array(items) => segment
                .parse::<usize>()
                .ok()
                .and_then(|index| items.get(index)),
            Value::Object(fields) => fields.get(segment),
            _ => None,
        };
        let Some(next) = next else {
            return Some(node);
        };
        current = next;
        // A constraint, origin or extension is described by its declaration,
        // not a declaration itself.
        if matches!(segment, "constraints" | "origin" | "extensions" | "roles") {
            return Some(node);
        }
        if current.get("identity").is_some_and(Value::is_string) {
            node = current;
        }
    }
    if current.is_array() {
        return None;
    }
    Some(node)
}

/// FR-208 Generalization / AC-12: the schema gate still refuses the document,
/// but its generic cross-reference diagnostic must retain the business rule's
/// actual typed cause. Namespace supertype entries are not checked further.
#[ix_trace_rs::string_edge]
fn business_generalization_refusal(
    document: &PackageDocument,
    located: &agent_ix_semantic_ir::diag::Located,
) -> Option<ModelRefusal> {
    use agent_ix_semantic_ir::constructs::{
        CONSTRUCT_TARGET_KIND, SUPERTYPE_CYCLE, UNRESOLVED_CONSTRUCT_REF,
    };
    let rest = located.pointer.strip_prefix("/ir/types/")?;
    let (position, member) = rest.split_once('/')?;
    if member != "supertypes" && !member.starts_with("supertypes/") {
        return None;
    }
    let types = document.tree.get("types")?.as_array()?;
    let node = types.get(position.parse::<usize>().ok()?)?;
    let owner = node.get("identity")?.as_str()?;
    if located.owner != owner {
        return None;
    }
    let ctx = NodeCtx::new(node, format!("$.types[{position}]"));
    let kind = ctx.kind_key().ok()?;
    let meanings = meaning_index(&document.tree).ok()?;
    let resolved = meanings.get(&(kind.0.to_owned(), kind.1.to_owned()))?;
    let supports_same_meaning_supertypes = [
        meaning::OBJECT_TYPE,
        meaning::EVENT_TYPE,
        meaning::RECORD_VALUE_TYPE,
        meaning::STATE_MACHINE,
        meaning::PROCESS,
    ]
    .contains(&resolved.as_str());
    if resolved == meaning::PROCESS
        && [CONSTRUCT_TARGET_KIND, SUPERTYPE_CYCLE].contains(&located.code)
    {
        // Process meaning validation belongs to normalization so it can
        // retain the declaration and report every ordered locus.
        return None;
    }
    if !supports_same_meaning_supertypes
        && [
            UNRESOLVED_CONSTRUCT_REF,
            CONSTRUCT_TARGET_KIND,
            SUPERTYPE_CYCLE,
        ]
        .contains(&located.code)
        && !ctx.array_field("supertypes").ok()?.is_empty()
    {
        let member = MemberPath::from_document_location(&ctx.at).name("supertypes");
        let mut refusal = unsupported_member(
            node,
            &ctx.at,
            member.clone(),
            format!("{resolved}:supertypes"),
        );
        refusal.detail = format!(
            "{}: {owner}: {member} are unsupported for {resolved}",
            ctx.at
        );
        return Some(refusal);
    }
    None
}

fn located_span(
    located: &agent_ix_semantic_ir::diag::Located,
) -> (Option<String>, Option<LocatedSpan>) {
    let Some(source) = &located.locus else {
        return (None, None);
    };
    let artifact = source
        .get("sourceIdentity")
        .and_then(agent_ix_semantic_ir::json::Json::as_str)
        .map(str::to_owned);
    let span = match (
        source
            .get("startLine")
            .and_then(agent_ix_semantic_ir::json::Json::as_i64),
        source
            .get("startColumn")
            .and_then(agent_ix_semantic_ir::json::Json::as_i64),
    ) {
        (Some(start_line), Some(start_column)) if start_line >= 0 && start_column >= 0 => {
            let position = Position {
                byte: 0,
                line: start_line as usize,
                column: start_column as usize,
            };
            Some(LocatedSpan {
                start: position,
                end: position,
            })
        }
        _ => None,
    };
    (artifact, span)
}

/// FR-154's `invalid_model_binding`/`malformed-declaration` refusal: the one
/// constructor every intake malformed-declaration refusal goes through.
fn malformed_declaration(
    node: String,
    artifact: Option<String>,
    span: Option<LocatedSpan>,
    member: MemberPath,
    detail: String,
) -> ModelRefusal {
    ModelRefusal {
        code: Code::InvalidModelBinding,
        cause: ModelRefusalCause::IntakeMalformedDeclaration {
            node,
            artifact,
            span,
            member,
        },
        detail,
    }
}

fn malformed_at(value: &Value, at: &str, reason: impl std::fmt::Display) -> ModelRefusal {
    malformed_member(value, at, MemberPath::from_document_location(at), reason)
}

/// A malformed-declaration refusal that names `node`, the declaration owning
/// `value`, rather than `value`'s own identity (a process step's member
/// refuses against the process).
pub(super) fn malformed_on(
    node: &str,
    value: &Value,
    at: &str,
    member: MemberPath,
    reason: impl std::fmt::Display,
) -> ModelRefusal {
    let (artifact, span) = node_span(value);
    malformed_declaration(
        node.to_owned(),
        artifact,
        span,
        member,
        format!("{at}: {reason}"),
    )
}

/// [`malformed_at`] for a refusal whose member is not the node's own
/// location (for example `constructs[].meaning`).
pub(super) fn malformed_member(
    value: &Value,
    at: &str,
    member: MemberPath,
    reason: impl std::fmt::Display,
) -> ModelRefusal {
    let (artifact, span) = node_span(value);
    let node = node_identity_label(value, at);
    malformed_declaration(node, artifact, span, member, format!("{at}: {reason}"))
}

pub(super) fn unsupported_at(value: &Value, at: &str, what: impl Into<String>) -> ModelRefusal {
    unsupported_member(value, at, MemberPath::from_document_location(at), what)
}

/// [`unsupported_at`] for a refusal whose member is not the node's own
/// location (for example `Operation.pre`).
pub(super) fn unsupported_member(
    value: &Value,
    at: &str,
    member: MemberPath,
    what: impl Into<String>,
) -> ModelRefusal {
    let node = node_identity_label(value, at);
    let what = what.into();
    ModelRefusal {
        code: Code::UnsupportedConstruct,
        cause: ModelRefusalCause::UnsupportedDeclarationForm {
            node,
            what: what.clone(),
            member,
        },
        detail: format!("{at}: construct meaning/capability {what:?} has no reader yet"),
    }
}

/// FR-103: `entry` (a `modifies`/`creates`/`deletes` frame entry) names no
/// declaration of the operation's own domain package. `node`/`artifact`/
/// `span` are the operation's own (`PendingFrame`'s own fields, read once
/// at intake).
fn missing_frame_declaration(
    node: String,
    artifact: Option<String>,
    span: Option<LocatedSpan>,
    entry: &str,
    at: &str,
) -> ModelRefusal {
    ModelRefusal {
        code: Code::MissingDeclaration,
        cause: ModelRefusalCause::FrameEntryMissing {
            node,
            artifact,
            span,
            entry: entry.to_owned(),
        },
        detail: format!("{at}: {entry:?} names no declaration of this domain package"),
    }
}

/// FR-103: `entry` (a `modifies`/`creates`/`deletes` frame entry) names a
/// declaration of this domain package, but of the wrong meaning for that
/// member (an object type for `modifies`, a field for `creates`/`deletes`,
/// and so on). See [`missing_frame_declaration`] for `node`/`artifact`/
/// `span`.
fn malformed_frame_entry(
    node: String,
    artifact: Option<String>,
    span: Option<LocatedSpan>,
    entry: &str,
    at: &str,
) -> ModelRefusal {
    ModelRefusal {
        code: Code::InvalidModelBinding,
        cause: ModelRefusalCause::FrameEntryMalformed {
            node,
            artifact,
            span,
            entry: entry.to_owned(),
            member: MemberPath::from_document_location(at),
        },
        detail: format!("{at}: {entry:?} names a declaration of a different meaning"),
    }
}

/// One IR node under reading: its own JSON value and dotted document path.
/// Every read helper reports a malformed-declaration/declaration-form
/// refusal against `value`'s own `identity`/`origin`, so a nested check
/// (a field's `typeRef`, a multiplicity's `lower`) still names the owning
/// declaration, not an anonymous sub-object with neither.
pub(super) struct NodeCtx<'a> {
    value: &'a Value,
    at: String,
}

impl<'a> NodeCtx<'a> {
    pub(super) fn new(value: &'a Value, at: impl Into<String>) -> Self {
        Self {
            value,
            at: at.into(),
        }
    }

    pub(super) fn malformed(&self, reason: impl std::fmt::Display) -> ModelRefusal {
        malformed_at(self.value, &self.at, reason)
    }

    /// A refusal at the node's own member `field` (`persists`, `members`).
    pub(super) fn malformed_in(&self, field: &str, reason: impl std::fmt::Display) -> ModelRefusal {
        self.malformed_member(
            MemberPath::from_document_location(&self.at).child(field),
            format_args!("{field}: {reason}"),
        )
    }

    pub(super) fn malformed_member(
        &self,
        member: MemberPath,
        reason: impl std::fmt::Display,
    ) -> ModelRefusal {
        malformed_member(self.value, &self.at, member, reason)
    }

    pub(super) fn str_field(&self, field: &'static str) -> Result<&'a str, ModelRefusal> {
        self.value
            .get(field)
            .and_then(Value::as_str)
            .ok_or_else(|| self.malformed_in(field, "missing or not a string"))
    }

    fn opt_str_field(&self, field: &str) -> Option<&'a str> {
        self.value.get(field).and_then(Value::as_str)
    }

    /// `value[field]` as an array, or `&[]` when the member is absent
    /// entirely (every array member the readers below touch is optional at
    /// the wire level, e.g. a business type's `fields`/`operations`, a
    /// field's `subsets`).
    pub(super) fn array_field(&self, field: &'static str) -> Result<&'a [Value], ModelRefusal> {
        match self.value.get(field) {
            None => Ok(&[]),
            Some(array) => array
                .as_array()
                .map(Vec::as_slice)
                .ok_or_else(|| self.malformed_in(field, "not an array")),
        }
    }

    /// `value[field]` as a list of identity strings. `agent-ix-semantic-ir`'s
    /// own `identity_list` validates every present item as an
    /// `ix://<owner>/<name>`-shaped string before [`validate_with_semantic_ir`]
    /// lets a document reach this reader; a non-string item still refuses
    /// here, so a dependency pin that stops guaranteeing it degrades to a
    /// refusal, not a panic.
    pub(super) fn identity_keys(
        &self,
        package: &str,
        field: &'static str,
    ) -> Result<Vec<DeclarationKey>, ModelRefusal> {
        self.array_field(field)?
            .iter()
            .enumerate()
            .map(|(position, item)| {
                item.as_str()
                    .map(|node| declaration_key(package, node))
                    .ok_or_else(|| {
                        self.malformed_in(&format!("{field}[{position}]"), "not a string")
                    })
            })
            .collect()
    }

    /// The `{module, name}` pair of this node's `kind` object, the key a
    /// `constructs[]` entry is indexed by (FR-208).
    fn kind_key(&self) -> Result<(&'a str, &'a str), ModelRefusal> {
        let kind = self
            .value
            .get("kind")
            .ok_or_else(|| self.malformed_in("kind", "missing"))?;
        let module = kind
            .get("module")
            .and_then(Value::as_str)
            .ok_or_else(|| self.malformed_in("kind.module", "missing or not a string"))?;
        let name = kind
            .get("name")
            .and_then(Value::as_str)
            .ok_or_else(|| self.malformed_in("kind.name", "missing or not a string"))?;
        Ok((module, name))
    }

    /// FR-154's own multiplicity shape (`model-complete.md`:167-169):
    /// `{lower, upper, ordered, unique}`. `lower` and `upper` were already
    /// read before this PR; `ordered` and `unique` are real wire members
    /// too (FCD's own `MULTIPLICITY_MEMBERS`), and FSpec admits no default
    /// for either -- a missing one refuses, rather than silently supplying
    /// FR-113's own field/end default the way this reader once did.
    fn multiplicity(&self, field: &'static str) -> Result<Multiplicity, ModelRefusal> {
        let object = self
            .value
            .get(field)
            .ok_or_else(|| self.malformed_in(field, "missing multiplicity"))?;
        let lower = object.get("lower").and_then(Value::as_u64).ok_or_else(|| {
            self.malformed_in(
                &format!("{field}.lower"),
                "missing or not a non-negative integer",
            )
        })?;
        let upper = match object.get("upper") {
            None | Some(Value::Null) => None,
            Some(value) => Some(value.as_u64().ok_or_else(|| {
                self.malformed_in(&format!("{field}.upper"), "not a non-negative integer")
            })?),
        };
        let ordered = object
            .get("ordered")
            .and_then(Value::as_bool)
            .ok_or_else(|| {
                self.malformed_in(&format!("{field}.ordered"), "missing or not a boolean")
            })?;
        let unique = object
            .get("unique")
            .and_then(Value::as_bool)
            .ok_or_else(|| {
                self.malformed_in(&format!("{field}.unique"), "missing or not a boolean")
            })?;
        Ok(Multiplicity {
            lower,
            upper,
            ordered,
            unique,
        })
    }
}

fn declaration_key(package: &str, node: &str) -> DeclarationKey {
    DeclarationKey {
        package: package.to_owned(),
        node: node.to_owned(),
    }
}

/// Validates `identity`'s form against the Identity row and returns the
/// node's own [`DeclarationKey`] built from `at`'s own identity string --
/// never a substituted or normalized one.
fn read_type_identity(
    package: &str,
    ctx: &NodeCtx<'_>,
) -> Result<(&'static str, DeclarationKey), ModelRefusal> {
    let identity = ctx.str_field("identity")?;
    if type_identity_segment(package, identity).is_none() {
        return Err(ctx.malformed_in(
            "identity",
            format!("{identity:?} is not ix://{package}/<artifact id>"),
        ));
    }
    Ok(("", declaration_key(package, identity)))
}

/// Whether an owner's operation names are validated at intake.
#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum OperationNames {
    /// Operation and parameter names are validated while the owner is read.
    Validated,
    /// The owner admits no operations; normalization refuses each operation
    /// with the owner refusal, which precedes any name refusal.
    OwnerRefuses,
}

/// The name an operation's contract clauses give its result; no parameter
/// takes it.
const RESULT_PARAMETER: &str = "result";

/// Refuses the second of two operations of one owner that share a `name`
/// under distinct identities (a repeated identity is refused before the
/// reader runs), naming both. Runs before any operation is read so the
/// name refusal precedes every refusal inside the later operation.
fn refuse_repeated_operation_name(
    package: &str,
    operations: &[Value],
    operations_at: &str,
) -> Result<(), ModelRefusal> {
    let mut seen: Vec<(&str, &str)> = Vec::with_capacity(operations.len());
    for (position, operation) in operations.iter().enumerate() {
        let (Some(name), Some(identity)) = (
            operation.get("name").and_then(Value::as_str),
            operation.get("identity").and_then(Value::as_str),
        ) else {
            continue;
        };
        if let Some((_, first)) = seen
            .iter()
            .find(|(seen_name, seen_identity)| *seen_name == name && *seen_identity != identity)
        {
            let at = format!("{operations_at}[{position}]");
            return Err(ModelRefusal {
                code: Code::AmbiguousDeclaration,
                cause: ModelRefusalCause::AmbiguousName {
                    key: declaration_key(package, identity),
                    member: MemberPath::from_document_location(&at).child("name"),
                },
                detail: format!(
                    "{at}: operation name {name:?} is declared by {first} and {identity}"
                ),
            });
        }
        seen.push((name, identity));
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
fn read_operation_parameter(
    package: &str,
    owner_identity: &str,
    param: &Value,
    at: &str,
    names: OperationNames,
) -> Result<OperationParameterRecord, ModelRefusal> {
    let ctx = NodeCtx::new(param, at);
    let node = ctx.str_field("identity")?;
    let Some(tail) = member_identity_name(owner_identity, node) else {
        return Err(ctx.malformed_in(
            "identity",
            format!("{node:?} is not {owner_identity}/<name>"),
        ));
    };
    let declared_name = ctx
        .opt_str_field("name")
        .filter(|_| names == OperationNames::Validated);
    if let Some(name) = declared_name {
        if name != tail {
            return Err(ctx.malformed_in(
                "name",
                format!("{name:?} is not the final segment {tail:?} of the identity {node:?}"),
            ));
        }
        if name == RESULT_PARAMETER {
            return Err(ModelRefusal {
                code: Code::AmbiguousDeclaration,
                cause: ModelRefusalCause::AmbiguousName {
                    key: declaration_key(package, node),
                    member: MemberPath::from_document_location(at).child("name"),
                },
                detail: format!(
                    "{at}: {RESULT_PARAMETER:?} names the operation's result, so no parameter of {owner_identity} takes it"
                ),
            });
        }
    }
    let type_ref = ctx.str_field("typeRef")?;
    // A `Clock` parameter is a place (FR-230 "Operation parameters").
    let value_type = read_member_value_type_ref(package, &ctx, type_ref, true)?;
    let multiplicity = ctx.multiplicity("multiplicity")?;
    let presence = match ctx.str_field("presence")? {
        "required" => Presence::Required,
        "optional" => Presence::Optional,
        other => {
            return Err(ctx.malformed_in(
                "presence",
                format!(
                    "{other:?} is not required/optional, the only presences this reader recognizes"
                ),
            ))
        }
    };
    Ok(OperationParameterRecord {
        key: declaration_key(package, node),
        value_type,
        multiplicity,
        presence,
    })
}

/// One operation's frame, read as raw identity strings only (FR-103): I1
/// resolves `modifies`/`creates`/`deletes` against the whole package's
/// declarations only after every node is read (`resolve_pending_frames`),
/// since an entry may name a sibling type's field or a type declared later
/// in the document (TC-458-AC-5: admission is order-independent).
pub(super) struct PendingFrame {
    /// This operation's own declaration key, to write the resolved
    /// [`OperationEffect`] back onto its [`OperationMemberRecord`].
    operation: DeclarationKey,
    /// The operation's own identity label, artifact and span, for a
    /// refusal naming the operation (the same triple
    /// [`ModelRefusalCause::IntakeMalformedDeclaration`] carries).
    node: String,
    artifact: Option<String>,
    span: Option<LocatedSpan>,
    /// Each member's entries, in document order, with the JSON path to
    /// report against.
    modifies: Vec<(String, String)>,
    creates: Vec<(String, String)>,
    deletes: Vec<(String, String)>,
    /// The declaring object type of an operation whose receiver is an
    /// object; `None` for an operation whose receiver is not (FR-154).
    receiver_type: Option<DeclarationKey>,
    /// The receiver-scoped `modifies self.f` entries (`modifies_receiver`).
    modifies_receiver: Vec<(String, String)>,
    /// `deletes self` (`deletes_receiver`).
    deletes_receiver: bool,
    /// The `deletes p` entries (`deletes_parameters`), each a parameter name.
    deletes_parameters: Vec<(String, String)>,
    /// The operation's parameters by name, to check each `deletes p` entry.
    parameters: Vec<(String, ValueTypeRef)>,
}

/// What an operation's receiver is (FR-154): the object `self` of an object
/// type, or no object (a process's run, a persistence interface).
#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum OperationReceiver {
    /// The operation's owner is an object type.
    Object,
    /// The operation's owner is not an object type.
    NoObject,
}

/// Which declaration the shared object reader reads (FR-154).
#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum ObjectShape {
    /// An object type.
    Object,
    /// An object type that declares `interfaceFeatures`.
    Interface,
    /// A process, whose receiver is a run.
    Process,
}

impl ObjectShape {
    fn receiver(self) -> OperationReceiver {
        match self {
            Self::Object | Self::Interface => OperationReceiver::Object,
            Self::Process => OperationReceiver::NoObject,
        }
    }
}

/// The members a frame object may carry (FR-154 "Inputs").
const FRAME_MEMBERS: [&str; 6] = [
    "modifies",
    "creates",
    "deletes",
    "modifies_receiver",
    "deletes_receiver",
    "deletes_parameters",
];

/// A frame's `deletes_receiver`: absent reads as `false`; a non-boolean
/// refuses at the member.
fn frame_deletes_receiver(ctx: &NodeCtx<'_>, frame: &Value) -> Result<bool, ModelRefusal> {
    match frame.get("deletes_receiver") {
        None => Ok(false),
        Some(value) => value
            .as_bool()
            .ok_or_else(|| ctx.malformed_in("frame.deletes_receiver", "not a boolean")),
    }
}

/// `frame[member]`'s entries as `(identity, at-path)` pairs, in document
/// order. `agent-ix-semantic-ir`'s own reader already validates this shape
/// (FR-103's own dependency note, `crates/semantic-ir/src/schema.rs`), but a
/// non-string entry still refuses here rather than panicking, the same
/// defensive posture every other reader in this module takes.
fn frame_entries(
    ctx: &NodeCtx<'_>,
    frame: &Value,
    frame_at: &str,
    member: &'static str,
    required: bool,
) -> Result<Vec<(String, String)>, ModelRefusal> {
    if required && frame.get(member).is_none() {
        return Err(ctx.malformed_in(&format!("frame.{member}"), "missing"));
    }
    let member_at = format!("{frame_at}.{member}");
    let member_ctx = NodeCtx::new(frame, member_at.clone());
    member_ctx
        .array_field(member)?
        .iter()
        .enumerate()
        .map(|(position, entry)| {
            let entry_at = format!("{member_at}[{position}]");
            entry
                .as_str()
                .map(|identity| (identity.to_owned(), entry_at.clone()))
                .ok_or_else(|| NodeCtx::new(entry, entry_at).malformed("not a string"))
        })
        .collect()
}

#[implements("FR-103-AC-13")]
pub(super) fn read_operation_member(
    package: &str,
    owner_identity: &str,
    owner: &NodeCtx<'_>,
    ctx: &NodeCtx<'_>,
    receiver: OperationReceiver,
    names: OperationNames,
    pending: &mut Vec<PendingFrame>,
) -> Result<OperationMemberRecord, ModelRefusal> {
    let operation = ctx.value;
    let at = ctx.at.as_str();
    let node = ctx.str_field("identity")?;
    if member_identity_name(owner_identity, node).is_none() {
        return Err(ctx.malformed_in(
            "identity",
            format!("{node:?} is not {owner_identity}/<name>"),
        ));
    }
    let params_at = format!("{at}.params");
    let parameters = ctx
        .array_field("params")?
        .iter()
        .enumerate()
        .map(|(position, param)| {
            read_operation_parameter(
                package,
                node,
                param,
                &format!("{params_at}[{position}]"),
                names,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let result = match operation.get("returns") {
        None => None,
        Some(returns) => {
            let returns_at = format!("{at}.returns");
            let returns_value_ctx = NodeCtx::new(returns, &returns_at);
            let type_ref = returns
                .get("typeRef")
                .and_then(Value::as_str)
                .ok_or_else(|| ctx.malformed_in("returns.typeRef", "missing or not a string"))?;
            // A `Clock` result is a place (FR-230 "Results").
            let mut value_type = read_value_type_ref(package, ctx, type_ref, true)?;
            if returns.get("decimal").is_some() {
                if value_type != ValueTypeRef::Native(NativeValueType::Decimal) {
                    return Err(ctx.malformed_in(
                        "returns.decimal",
                        "a result-level Decimal policy types only a native Decimal typeRef",
                    ));
                }
                let decimal = read_decimal_value_type(node, &returns_value_ctx, &returns_at, None)?;
                value_type = ValueTypeRef::Resolved(Box::new(ValueType::Decimal(decimal)));
            }
            let multiplicity = ctx.multiplicity_of(returns, "returns.multiplicity")?;
            Some(OperationResult {
                value_type,
                multiplicity,
            })
        }
    };
    // FR-103: `pre` and `post` are the operation's own `requires` and
    // `ensures`. They are FR-146 expressions, which `crate::model` does not
    // parse so their text is
    // kept verbatim with its source identity.
    let key = declaration_key(package, node);
    let requires = read_contract_clauses(owner, ctx, &key, "pre", true)?;
    let ensures = read_contract_clauses(owner, ctx, &key, "post", false)?;
    // FR-103: `frame` (model-complete.md's Frames row). An absent frame, or
    // one whose three members are all absent or empty, reads as the empty
    // effect; a frame that declares anything is queued for
    // `resolve_pending_frames` rather than resolved (or refused) here.
    if let Some(frame) = operation.get("frame") {
        let frame_at = format!("{at}.frame");
        let members = frame
            .as_object()
            .ok_or_else(|| ctx.malformed_in("frame", "not an object"))?;
        if let Some(unnamed) = members
            .keys()
            .find(|member| !FRAME_MEMBERS.contains(&member.as_str()))
        {
            return Err(ctx.malformed_in(&format!("frame.{unnamed}"), "not a frame member"));
        }
        let modifies = frame_entries(ctx, frame, &frame_at, "modifies", true)?;
        let creates = frame_entries(ctx, frame, &frame_at, "creates", true)?;
        let deletes = frame_entries(ctx, frame, &frame_at, "deletes", true)?;
        let modifies_receiver = frame_entries(ctx, frame, &frame_at, "modifies_receiver", false)?;
        let deletes_receiver = frame_deletes_receiver(ctx, frame)?;
        let deletes_parameters = frame_entries(ctx, frame, &frame_at, "deletes_parameters", false)?;
        // FSpec FR-013: a process operation's receiver is a run, not an
        // object, so it takes no receiver-scoped entry; refused before any
        // entry is read.
        if receiver == OperationReceiver::NoObject {
            if !modifies_receiver.is_empty() {
                return Err(ctx.malformed_in(
                    "frame.modifies_receiver",
                    "the receiver of this operation is not an object",
                ));
            }
            if deletes_receiver {
                return Err(ctx.malformed_in(
                    "frame.deletes_receiver",
                    "the receiver of this operation is not an object",
                ));
            }
        }
        if !(modifies.is_empty()
            && creates.is_empty()
            && deletes.is_empty()
            && modifies_receiver.is_empty()
            && !deletes_receiver
            && deletes_parameters.is_empty())
        {
            let (artifact, span) = node_span(operation);
            pending.push(PendingFrame {
                operation: declaration_key(package, node),
                node: node_identity_label(operation, at),
                artifact,
                span,
                modifies,
                creates,
                deletes,
                receiver_type: (receiver == OperationReceiver::Object)
                    .then(|| declaration_key(package, owner_identity)),
                modifies_receiver,
                deletes_receiver,
                deletes_parameters,
                parameters: parameters
                    .iter()
                    .filter_map(|parameter| {
                        member_identity_name(node, &parameter.key.node)
                            .map(|name| (name.to_owned(), parameter.value_type.clone()))
                    })
                    .collect(),
            });
        }
    }
    Ok(OperationMemberRecord {
        key,
        owner: declaration_key(package, owner_identity),
        parameters,
        result,
        // Resolved from `pending` by `resolve_pending_frames`, once every
        // node of the document is read; the empty effect until then.
        effect: OperationEffect::default(),
        requires,
        ensures,
        // A domain package supplies no body. The assembler sets this from the
        // unit's `operation-body` declarations (FR-103, FR-302).
        has_body: false,
        // `model-complete.md`:162: the inline `redefines` property names the
        // operation this one redefines; dispatch linking walks it to build
        // the redefinition family.
        redefines: ctx
            .opt_str_field("redefines")
            .map(|target| declaration_key(package, target)),
    })
}

/// An operation's `member` list (`pre` or `post`) as kept contract clauses,
/// in declared order. `required` is true for `pre`, which the reader has
/// always required to be an array; an absent `post` is the empty list.
#[implements("FR-103-AC-13")]
fn read_contract_clauses(
    owner: &NodeCtx<'_>,
    ctx: &NodeCtx<'_>,
    operation: &DeclarationKey,
    member: &'static str,
    required: bool,
) -> Result<Vec<OperationContractClause>, ModelRefusal> {
    if !required && ctx.value.get(member).is_none() {
        return Ok(Vec::new());
    }
    ctx.array_field(member)?
        .iter()
        .enumerate()
        .map(|(position, entry)| {
            let Some(clause_id) = entry.as_str() else {
                return Err(
                    ctx.malformed_in(&format!("{member}[{position}]"), "not a clause id string")
                );
            };
            let clause = owner
                .value
                .get("clauses")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .find(|clause| clause.get("clauseId").and_then(Value::as_str) == Some(clause_id))
                .ok_or_else(|| {
                    let node = owner
                        .value
                        .get("identity")
                        .and_then(Value::as_str)
                        .unwrap_or_default();
                    let reference = format!("{node}/{clause_id}");
                    let path = super::process::reader_pointer(&ctx.at, member, position);
                    let member_path = MemberPath::from_document_location(&ctx.at)
                        .child(member)
                        .child(&position.to_string())
                        .operation_contract();
                    ModelRefusal {
                        code: Code::MissingDeclaration,
                        cause: ModelRefusalCause::IntakeMissingDeclaration {
                            node: node.to_owned(),
                            reference: reference.clone(),
                            origin: ctx.value.get("origin").cloned().unwrap_or(Value::Null),
                            path,
                            member: member_path.clone(),
                        },
                        detail: format!(
                            "{member_path}: {reference:?} names no clause of its owning type"
                        ),
                    }
                })?;
            let (artifact, span) = node_span(clause);
            let identity = clause
                .get("identity")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    ctx.malformed_in(
                        &format!("{member}[{position}]"),
                        format!("clause {clause_id:?} has no identity string"),
                    )
                })?;
            Ok(OperationContractClause {
                operation: operation.clone(),
                position,
                clause: declaration_key(&operation.package, identity),
                language: clause
                    .get("language")
                    .and_then(Value::as_str)
                    .ok_or_else(|| {
                        ctx.malformed_in(
                            &format!("{member}[{position}]"),
                            format!("clause {clause_id:?} has no language string"),
                        )
                    })?
                    .to_owned(),
                text: clause
                    .get("text")
                    .and_then(Value::as_str)
                    .ok_or_else(|| {
                        ctx.malformed_in(
                            &format!("{member}[{position}]"),
                            format!("clause {clause_id:?} has no text string"),
                        )
                    })?
                    .to_owned(),
                artifact,
                span,
            })
        })
        .collect()
}

/// Reads a persistence-interface declaration and its ordinary operation
/// members. The interface itself is original-only; its operations retain the
/// normal operation records for signature checking.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-208-AC-7")]
pub(super) fn read_persistence_interface(
    package: &str,
    node: &str,
    ctx: &NodeCtx<'_>,
    type_meanings: &HashMap<&str, &str>,
    records: &mut Vec<DomainPackageRecord>,
    pending: &mut Vec<PendingFrame>,
) -> Result<(), ModelRefusal> {
    if !ctx.array_field("supertypes")?.is_empty() {
        return Err(unsupported_at(
            ctx.value,
            &ctx.at,
            format!("{}:supertypes", meaning::PERSISTENCE_INTERFACE),
        ));
    }
    for forbidden in ["fields", "relationships", "identityFields"] {
        if let Some(member) = ctx.array_field(forbidden)?.first() {
            let at = format!("{}.{}[0]", ctx.at, forbidden);
            return Err(NodeCtx::new(member, at).malformed(
                "a persistence interface owns no fields, relationships or identity fields",
            ));
        }
    }
    let persists = ctx.identity_keys(package, "persists")?;
    if persists.is_empty() {
        return Err(ctx.malformed_in(
            "persists",
            "a persistence interface names one or more object types",
        ));
    }
    for (position, target) in persists.iter().enumerate() {
        let target_at = NodeCtx::new(ctx.value, format!("{}.persists[{position}]", ctx.at));
        match type_meanings.get(target.node.as_str()) {
            Some(&meaning::OBJECT_TYPE) => {}
            Some(_) => return Err(target_at.malformed("persists: target is not an object type")),
            None => {
                return Err(ModelRefusal {
                    code: Code::DanglingReference,
                    cause: ModelRefusalCause::UnknownMember {
                        record: declaration_key(package, node),
                        member: target.clone(),
                    },
                    detail: format!(
                        "{}.persists[{position}]: names no type of this domain package: {}",
                        ctx.at, target.node
                    ),
                });
            }
        }
    }
    let operations = ctx.array_field("operations")?;
    if operations.is_empty() {
        return Err(ctx.malformed_in(
            "operations",
            "a persistence interface declares one or more operations",
        ));
    }
    refuse_repeated_operation_name(package, operations, &format!("{}.operations", ctx.at))?;
    for (position, operation) in operations.iter().enumerate() {
        let operation_at = format!("{}.operations[{position}]", ctx.at);
        if let Some(pre) = operation.get("pre").and_then(Value::as_array) {
            if !pre.is_empty() {
                return Err(unsupported_member(
                    operation,
                    &operation_at,
                    MemberPath::new(MemberRoot::Operation).name("pre"),
                    format!("{}:operation-pre", meaning::PERSISTENCE_INTERFACE),
                ));
            }
        }
        records.push(DomainPackageRecord::OperationMember(read_operation_member(
            package,
            node,
            ctx,
            &NodeCtx::new(operation, operation_at),
            OperationReceiver::NoObject,
            OperationNames::Validated,
            pending,
        )?));
    }
    for (position, clause) in ctx.array_field("clauses")?.iter().enumerate() {
        let clause_ctx = NodeCtx::new(clause, format!("{}.clauses[{position}]", ctx.at));
        if clause_ctx.str_field("language")? == "filament" {
            return Err(unsupported_at(
                clause,
                &clause_ctx.at,
                format!("{}:clauses", meaning::PERSISTENCE_INTERFACE),
            ));
        }
    }
    records.push(DomainPackageRecord::PersistenceInterface(
        PersistenceInterfaceRecord {
            key: declaration_key(package, node),
            persists,
        },
    ));
    read_clauses(package, node, ctx, records)
}

impl<'a> NodeCtx<'a> {
    /// [`Self::multiplicity`], reading from an arbitrary sub-value (e.g. an
    /// operation's `returns` object) rather than `self.value` directly,
    /// while still reporting against `self`'s own node identity/origin.
    fn multiplicity_of(&self, container: &Value, at: &str) -> Result<Multiplicity, ModelRefusal> {
        let object = container
            .get("multiplicity")
            .ok_or_else(|| self.malformed_in(at, "missing multiplicity"))?;
        let lower = object.get("lower").and_then(Value::as_u64).ok_or_else(|| {
            self.malformed_in(
                &format!("{at}.lower"),
                "missing or not a non-negative integer",
            )
        })?;
        let upper = match object.get("upper") {
            None | Some(Value::Null) => None,
            Some(value) => Some(value.as_u64().ok_or_else(|| {
                self.malformed_in(&format!("{at}.upper"), "not a non-negative integer")
            })?),
        };
        let ordered = object
            .get("ordered")
            .and_then(Value::as_bool)
            .ok_or_else(|| {
                self.malformed_in(&format!("{at}.ordered"), "missing or not a boolean")
            })?;
        let unique = object
            .get("unique")
            .and_then(Value::as_bool)
            .ok_or_else(|| {
                self.malformed_in(&format!("{at}.unique"), "missing or not a boolean")
            })?;
        Ok(Multiplicity {
            lower,
            upper,
            ordered,
            unique,
        })
    }
}

/// Resolves a data-value `typeRef` (field, parameter or `returns` alike -- FR-154's
/// Fields row, `model-complete.md`:157: "`typeRef` names a native value
/// type, or a type of the package"): the sole resolver every `typeRef` site
/// goes through. `ix://filament/native/<Name>` names one of
/// [`NativeValueType`]'s closed set and resolves to [`ValueTypeRef::Native`],
/// declaring no node of `package` -- refusing `malformed-declaration` for a
/// `<Name>` outside that set, and `unsupported_construct`/`declaration-form`
/// for a native type whose required parameters
/// [`unsupported_native_parameters`] names as unexpressable
/// (shared-grammar.md's `Rational`/`Decimal`/`Text` productions). Any other
/// `typeRef` must itself be `ix://<package>/<artifact id>`, a node of
/// `package` (the same Identity-row form `read_type_identity` already
/// enforces for a declaration's own `identity`), and resolves to
/// [`ValueTypeRef::Package`].
#[ix_trace_rs::string_edge]
fn read_value_type_ref(
    package: &str,
    ctx: &NodeCtx<'_>,
    type_ref: &str,
    allow_clock: bool,
) -> Result<ValueTypeRef, ModelRefusal> {
    if let Some(name) = type_ref.strip_prefix("ix://filament/unit/") {
        // A unit of this package may be named by its package path too,
        // `ix://filament/unit/<package>/<name>` (FR-230-AC-17).
        let name = name
            .strip_prefix(package)
            .and_then(|rest| rest.strip_prefix('/'))
            .unwrap_or(name);
        if name.is_empty() || name.contains('/') {
            return Err(ctx.malformed_in(
                "typeRef",
                format!("{type_ref:?} is not a unit reference with a name"),
            ));
        }
        return Ok(ValueTypeRef::Unit(name.to_owned()));
    }
    if let Some(name) = type_ref.strip_prefix(native::PREFIX) {
        if name == "Clock" && allow_clock {
            return Ok(ValueTypeRef::Clock);
        }
        let native = name.parse::<NativeValueType>().map_err(|()| {
            ctx.malformed_in(
                "typeRef",
                format!("{type_ref:?} names no native value type FSL declares"),
            )
        })?;
        // A profile belongs to the Text value type; FSL reads no second
        // spelling of it on a String-typed member (FR-056's Text paragraph).
        if native == NativeValueType::String && ctx.value.get("textProfile").is_some() {
            return Err(unsupported_member(
                ctx.value,
                &ctx.at,
                MemberPath::from_document_location(&ctx.at).child("textProfile"),
                "textProfile",
            ));
        }
        return Ok(ValueTypeRef::Native(native));
    }
    if type_identity_segment(package, type_ref).is_none() {
        return Err(ctx.malformed_in(
            "typeRef",
            format!("{type_ref:?} is not ix://filament/native/<Name>, ix://filament/unit/<name> or ix://{package}/<artifact id>"),
        ));
    }
    Ok(ValueTypeRef::Package(declaration_key(package, type_ref)))
}

/// Resolve a field or operation parameter's declared type, including the
/// filament-core-data policy that types a direct native Decimal member.
#[ix_trace_rs::string_edge]
fn read_member_value_type_ref(
    package: &str,
    ctx: &NodeCtx<'_>,
    type_ref: &str,
    allow_clock: bool,
) -> Result<ValueTypeRef, ModelRefusal> {
    let value_type = read_value_type_ref(package, ctx, type_ref, allow_clock)?;
    if ctx.value.get("decimal").is_none() {
        return Ok(value_type);
    }
    if value_type != ValueTypeRef::Native(NativeValueType::Decimal) {
        return Err(ctx.malformed_in(
            "decimal",
            "a member-level Decimal policy types only a native Decimal typeRef",
        ));
    }
    let node = ctx.str_field("identity")?;
    let decimal = read_decimal_value_type(node, ctx, &ctx.at, None)?;
    Ok(ValueTypeRef::Resolved(Box::new(ValueType::Decimal(
        decimal,
    ))))
}

/// The `bound` of a map type `type_value` (FR-154 "Map types"): an object of
/// exactly an integer `lower` of at least `0` and, when present, an integer
/// `upper` of at least `0`. A `lower` above `upper`, or above `0` with no
/// `upper`, is `unpreserved-model-meaning` at `TypeDefinition.bound`.
fn read_map_bound(
    ctx: &NodeCtx<'_>,
    type_value: &Value,
) -> Result<(u64, Option<u64>), ModelRefusal> {
    let Some(bound) = type_value.get("bound") else {
        return Err(ctx.malformed_in("bound", "missing"));
    };
    let Some(object) = bound.as_object() else {
        return Err(ctx.malformed_in("bound", "not an object"));
    };
    let Some(lower) = object.get("lower").and_then(Value::as_u64) else {
        return Err(ctx.malformed_in("bound", "lower is missing or not a non-negative integer"));
    };
    let upper = match object.get("upper") {
        None => None,
        Some(upper) => match upper.as_u64() {
            Some(upper) => Some(upper),
            None => {
                return Err(ctx.malformed_in("bound", "upper is not a non-negative integer"));
            }
        },
    };
    // `lower` and, when present, `upper` are read above: any further member
    // makes the object larger than those.
    if object.len() != 1 + usize::from(upper.is_some()) {
        return Err(ctx.malformed_in("bound", "declares a member other than lower and upper"));
    }
    if upper.is_none_or(|upper| lower > upper) && (lower > 0 || upper.is_some()) {
        let mut refusal = ctx.malformed_in(
            "bound",
            "a map without a maximum has a lower bound of 0, and a lower bound is at most its upper",
        );
        if let ModelRefusalCause::IntakeMalformedDeclaration {
            node,
            artifact,
            span,
            member,
        } = refusal.cause
        {
            refusal.cause = ModelRefusalCause::UnpreservedModelMeaning {
                node,
                artifact,
                span,
                member,
            };
        }
        return Err(refusal);
    }
    Ok((lower, upper))
}

/// Whether `identity` names an alias, directly or through aliases, of native
/// `Clock` or of a unit. The chain is walked once on the spot, so a cycle ends
/// it and reports `false`.
#[implements("FR-106-AC-88")]
#[ix_trace_rs::string_edge]
fn names_bounded_alias(
    types: &[Value],
    type_positions: &HashMap<String, usize>,
    identity: &str,
) -> bool {
    let mut seen = std::collections::BTreeSet::new();
    let mut current = identity;
    while seen.insert(current) {
        let Some(node) = type_positions
            .get(current)
            .and_then(|position| types.get(*position))
        else {
            return false;
        };
        let alias = node.get("kind").and_then(Value::as_str) == Some("alias");
        match node.get("target").and_then(Value::as_str) {
            Some("ix://filament/native/Clock") => return alias,
            Some(target) if alias && target.starts_with("ix://filament/unit/") => return true,
            Some(target) if alias => current = target,
            _ => return false,
        }
    }
    false
}

/// The `min`/`max` constraints of type node `ctx` on clocks and units
/// (FCD #315, FR-230 "Clock constraints on a type", FSpec FR-154 "Unit
/// bounds"): on the alias `alias` of `Clock` or of a unit when it is one,
/// which every constraint must name, or else each constraint of the node,
/// whatever its kind, whose `appliesTo` is `ix://filament/native/Clock`, a
/// unit, or a type `bounded_alias` reports as an alias of either; the other
/// constraints of such a node are outside this reading.
///
/// # Errors
///
/// `malformed-declaration` at a constraint of an alias that names another
/// type or another keyword, at a bound that is no canonical rational
/// number (or a negative one on clocks), and at the later of a `min` above
/// a `max` on the same type.
#[implements("FR-106-AC-88")]
#[ix_trace_rs::string_edge]
fn read_value_bounds(
    package: &str,
    ctx: &NodeCtx<'_>,
    at: &str,
    node: &str,
    alias: Option<(&DeclarationKey, &ValueTypeRef)>,
    bounded_alias: &dyn Fn(&str) -> bool,
) -> Result<Vec<DomainPackageRecord>, ModelRefusal> {
    let mut bounds: Vec<ValueBoundRecord> = Vec::new();
    for (position, constraint) in ctx.array_field("constraints")?.iter().enumerate() {
        let constraint_ctx = NodeCtx::new(constraint, format!("{at}.constraints[{position}]"));
        let applies = constraint_ctx.str_field("appliesTo")?;
        let (named_alias, target) = match alias {
            Some((alias, target)) => {
                if declaration_key(package, applies) != *alias {
                    return Err(constraint_ctx
                        .malformed_in("appliesTo", "an alias's constraint names the alias"));
                }
                (Some(alias.clone()), target.clone())
            }
            None if applies == "ix://filament/native/Clock" => (None, ValueTypeRef::Clock),
            None if applies.starts_with("ix://filament/unit/") => (
                None,
                read_value_type_ref(package, &constraint_ctx, applies, false)?,
            ),
            None if bounded_alias(applies) => {
                let key = declaration_key(package, applies);
                (Some(key.clone()), ValueTypeRef::Package(key))
            }
            None => continue,
        };
        let upper = match constraint_ctx.str_field("keyword")? {
            "max" => true,
            "min" => false,
            other => {
                return Err(constraint_ctx.malformed_in(
                    "keyword",
                    format!("{other:?} states no bound on a clock or a quantity"),
                ));
            }
        };
        let value = constraint
            .get("operands")
            .and_then(|operands| operands.get("value"))
            .and_then(Value::as_str)
            .and_then(canonical_rational)
            .filter(|value| target != ValueTypeRef::Clock || !value.numerator().is_negative())
            .ok_or_else(|| {
                constraint_ctx.malformed_in(
                    "operands",
                    "a bound is a canonical rational number, never negative on clocks",
                )
            })?;
        // FSpec FR-154-AC-29: a `min` above a `max` on the same type.
        let crossed = bounds.iter().any(|earlier| {
            earlier.target == target
                && earlier.alias == named_alias
                && earlier.upper != upper
                && if upper {
                    earlier.value > value
                } else {
                    value > earlier.value
                }
        });
        if crossed {
            return Err(constraint_ctx.malformed_in(
                "operands",
                "a `min` above a `max` on the same type admits no value",
            ));
        }
        bounds.push(ValueBoundRecord {
            key: declaration_key(package, constraint_ctx.str_field("identity")?),
            owner: declaration_key(package, node),
            alias: named_alias,
            target,
            upper,
            value,
        });
    }
    Ok(bounds
        .into_iter()
        .map(DomainPackageRecord::ValueBound)
        .collect())
}

/// The rational number `text` spells canonically, as a unit's `scale` is
/// spelled: `n` or `n/d` in lowest terms with `d > 1`, no sign but a `-`
/// on a negative `n`, no leading zero.
#[ix_trace_rs::string_edge]
fn canonical_rational(text: &str) -> Option<filament_exact::Rational> {
    let (numerator, denominator) = match text.split_once('/') {
        Some((numerator, denominator)) => (numerator, Some(denominator)),
        None => (text, None),
    };
    let integer = |digits: &str| -> Option<i128> {
        let unsigned = digits.strip_prefix('-').unwrap_or(digits);
        let canonical = !unsigned.is_empty()
            && unsigned.bytes().all(|byte| byte.is_ascii_digit())
            && (unsigned == "0" || !unsigned.starts_with('0'))
            && digits != "-0";
        canonical.then(|| digits.parse().ok()).flatten()
    };
    let numerator = integer(numerator)?;
    let denominator = match denominator {
        None => 1,
        Some(denominator) => {
            let denominator = integer(denominator)?;
            let (mut a, mut b) = (numerator.unsigned_abs(), denominator.unsigned_abs());
            while b != 0 {
                (a, b) = (b, a % b);
            }
            if denominator < 2 || a != 1 {
                return None;
            }
            denominator
        }
    };
    filament_exact::Rational::new(
        filament_exact::Integer::from(numerator),
        filament_exact::Integer::from(denominator),
    )
    .ok()
}

/// Read one Decimal policy and its value bounds as the exact coefficient
/// interval used by the checked type. `base` is the Decimal value type an
/// alias narrows; a policy-carrying node starts from the precision domain.
#[ix_trace_rs::string_edge]
fn read_decimal_value_type(
    node: &str,
    ctx: &NodeCtx<'_>,
    at: &str,
    base: Option<&DecimalType>,
) -> Result<DecimalType, ModelRefusal> {
    if ctx.value.get("unit").is_some() {
        return Err(ctx.malformed_in("unit", "unit is supported only by a rational value type"));
    }

    let (mut lower, mut upper, scale) = if let Some(base) = base {
        if ctx.value.get("decimal").is_some() {
            return Err(ctx.malformed_in(
                "decimal",
                "an alias carries a policy only when it directly targets native Decimal",
            ));
        }
        (
            base.lower().clone(),
            base.upper().clone(),
            u64::from(base.max_scale()),
        )
    } else {
        let policy = ctx
            .value
            .get("decimal")
            .and_then(Value::as_object)
            .ok_or_else(|| ctx.malformed_in("decimal", "missing Decimal policy"))?;
        let precision = policy
            .get("precision")
            .and_then(Value::as_u64)
            .filter(|precision| (1..=38).contains(precision))
            .ok_or_else(|| ctx.malformed_in("decimal.precision", "expected 1..=38"))?;
        let scale = policy
            .get("scale")
            .and_then(Value::as_u64)
            .filter(|scale| *scale <= precision)
            .ok_or_else(|| {
                ctx.malformed_in(
                    "decimal.scale",
                    "expected a non-negative scale no greater than precision",
                )
            })?;
        let maximum = Integer::power_of_ten(precision).sub(&Integer::one());
        (maximum.neg(), maximum, scale)
    };

    const KEYWORDS: [&str; 4] = ["min", "max", "exclusiveMin", "exclusiveMax"];
    let constraints = ctx.array_field("constraints")?;
    // Preserve the specified validation order: unsupported keyword before a
    // duplicate, then range consistency after every bound has been applied.
    for (position, constraint) in constraints.iter().enumerate() {
        let constraint_at = format!("{at}.constraints[{position}]");
        let constraint_ctx = NodeCtx::new(constraint, constraint_at.clone());
        let keyword = constraint_ctx.str_field("keyword")?;
        if !KEYWORDS.contains(&keyword) {
            return Err(unsupported_member(
                constraint,
                &constraint_at,
                MemberPath::from_document_location(&constraint_at).child("keyword"),
                format!("{}:constraints:{keyword}", meaning::VALUE_TYPE),
            ));
        }
    }

    let mut seen = std::collections::BTreeSet::new();
    for (position, constraint) in constraints.iter().enumerate() {
        let constraint_at = format!("{at}.constraints[{position}]");
        let constraint_ctx = NodeCtx::new(constraint, constraint_at);
        let keyword = constraint_ctx.str_field("keyword")?;
        if !seen.insert(keyword) {
            return Err(
                constraint_ctx.malformed_in("keyword", format!("{keyword:?} is declared twice"))
            );
        }
        if let Some(applies_to) = constraint.get("appliesTo").and_then(Value::as_str) {
            if applies_to != node {
                return Err(constraint_ctx.malformed_in(
                    "appliesTo",
                    format!("{keyword} applies to {applies_to:?}, not this Decimal node"),
                ));
            }
        }
        let operand = constraint
            .get("operands")
            .and_then(|operands| operands.get("value"))
            .and_then(Value::as_str)
            .and_then(|text| decimal_coefficient(text, scale))
            .ok_or_else(|| {
                constraint_ctx.malformed_in(
                    "operands.value",
                    format!("{keyword}: expected a canonical Decimal value at scale {scale}"),
                )
            })?;
        match keyword {
            "min" => lower = lower.max(operand),
            "exclusiveMin" => {
                let successor = operand.add(&Integer::one());
                lower = lower.max(successor);
            }
            "max" => upper = upper.min(operand),
            "exclusiveMax" => {
                let predecessor = operand.sub(&Integer::one());
                upper = upper.min(predecessor);
            }
            _ => unreachable!("Decimal constraint keyword was checked above"),
        }
    }
    if lower > upper {
        return Err(ctx.malformed_in(
            "constraints",
            format!("coefficient lower bound {lower} is greater than upper bound {upper}"),
        ));
    }
    DecimalType::new(lower, upper, scale, scale, RoundingMode::Exact)
        .map_err(|_| ctx.malformed_in("constraints", "invalid Decimal coefficient bounds"))
}

/// Convert a canonical decimal string into its coefficient at `scale`,
/// without passing through a floating-point value.
#[ix_trace_rs::string_edge]
fn decimal_coefficient(text: &str, scale: u64) -> Option<Integer> {
    let (negative, unsigned) = match text.strip_prefix('-') {
        Some(unsigned) => (true, unsigned),
        None => (false, text),
    };
    let (whole, fraction) = unsigned.split_once('.').unwrap_or((unsigned, ""));
    if whole.is_empty()
        || !whole.bytes().all(|byte| byte.is_ascii_digit())
        || (whole.len() > 1 && whole.starts_with('0'))
        || fraction.bytes().any(|byte| !byte.is_ascii_digit())
        || fraction.len() as u64 > scale
        || text == "-0"
        || text.ends_with('.')
        || text.starts_with('+')
    {
        return None;
    }
    // The coefficient is the digits of `whole.fraction` padded to `scale`
    // places. Leading zeros (`0.0001` at scale 4) are not part of an integer
    // literal, so the digit string is trimmed before it is parsed.
    let padding = "0".repeat((scale - fraction.len() as u64) as usize);
    let digits = format!("{whole}{fraction}{padding}");
    let digits = digits.trim_start_matches('0');
    let mut coefficient = if digits.is_empty() {
        Integer::zero()
    } else {
        digits.parse::<Integer>().ok()?
    };
    if negative {
        coefficient = coefficient.neg();
    }
    Some(coefficient)
}

#[ix_trace_rs::string_edge]
fn read_field_member(
    package: &str,
    owner_identity: &str,
    field: &Value,
    at: &str,
    position: usize,
) -> Result<FieldMemberRecord, ModelRefusal> {
    let ctx = NodeCtx::new(field, at);
    let node = ctx.str_field("identity")?;
    if member_identity_name(owner_identity, node).is_none() {
        return Err(ctx.malformed_in(
            "identity",
            format!("{node:?} is not {owner_identity}/<name>"),
        ));
    }
    let type_ref = ctx.str_field("typeRef")?;
    // FR-230 models Clock as a place, so only a field reader can admit it;
    // parameters and results use the ordinary data value algebra.
    let value_type = read_member_value_type_ref(package, &ctx, type_ref, true)?;
    let multiplicity = ctx.multiplicity("multiplicity")?;
    // FSpec's own Presence row (`model-complete.md`:158): `presence` is
    // exactly `required` or `optional`, independent of `multiplicity`'s
    // lower bound; any other value is `malformed-declaration` per the
    // Presence row, refusing rather than aborting, so a future FCD pin
    // widening this enum degrades to a refusal, not a crash.
    let presence = match ctx.str_field("presence")? {
        "required" => Presence::Required,
        "optional" => Presence::Optional,
        other => {
            return Err(ctx.malformed_in(
                "presence",
                format!(
                    "{other:?} is not required/optional, the only presences this reader recognizes"
                ),
            ))
        }
    };
    let subsets = ctx.identity_keys(package, "subsets")?;
    let redefines = ctx
        .opt_str_field("redefines")
        .map(|target| declaration_key(package, target));
    Ok(FieldMemberRecord {
        key: declaration_key(package, node),
        owner: declaration_key(package, owner_identity),
        value_type,
        multiplicity,
        presence,
        subsets,
        redefines,
        position,
    })
}

/// Reads an `OBJECT_TYPE`/`SYSTEMS_INTERFACE` type into an
/// [`ObjectTypeRecord`] plus one [`FieldMemberRecord`]/[`OperationMemberRecord`]
/// per declared field/operation and one [`RelationshipRecord`] per declared
/// inline relationship, appending all of them to `records` in the type's
/// own field-then-operation-then-relationship order.
pub(super) fn read_object_type(
    package: &str,
    type_value: &Value,
    node: &str,
    at: &str,
    shape: ObjectShape,
    records: &mut Vec<DomainPackageRecord>,
    pending: &mut Vec<PendingFrame>,
) -> Result<(), ModelRefusal> {
    let ctx = NodeCtx::new(type_value, at);
    let supertypes = ctx.identity_keys(package, "supertypes")?;
    // `agent-ix-semantic-ir`'s own `expect_bool` guarantees `abstract`, when
    // present, is a boolean, before this reader sees the document; a
    // non-boolean still refuses here rather than panicking. Absent reads as
    // `false` (FSpec's own default for the property).
    let abstract_type = match type_value.get("abstract") {
        None => false,
        Some(value) => value
            .as_bool()
            .ok_or_else(|| ctx.malformed_in("abstract", "not a boolean"))?,
    };
    let receiver = shape.receiver();
    let interface_features = if shape == ObjectShape::Interface {
        Some(ctx.identity_keys(package, "featureOrder")?)
    } else {
        None
    };
    records.push(DomainPackageRecord::ObjectType(ObjectTypeRecord {
        key: declaration_key(package, node),
        interface_features,
        abstract_type,
        supertypes,
    }));
    let fields_at = format!("{at}.fields");
    for (position, field) in ctx.array_field("fields")?.iter().enumerate() {
        records.push(DomainPackageRecord::FieldMember(read_field_member(
            package,
            node,
            field,
            &format!("{fields_at}[{position}]"),
            position,
        )?));
    }
    let operations_at = format!("{at}.operations");
    let operations = ctx.array_field("operations")?;
    refuse_repeated_operation_name(package, operations, &operations_at)?;
    for (position, operation) in operations.iter().enumerate() {
        records.push(DomainPackageRecord::OperationMember(read_operation_member(
            package,
            node,
            &ctx,
            &NodeCtx::new(operation, format!("{operations_at}[{position}]")),
            receiver,
            OperationNames::Validated,
            pending,
        )?));
    }
    // A type's own inline `relationships[]` is FSpec's Relationship
    // declaration kind (model-complete.md's Relationships row), read by
    // `read_relationship` -- FCD #199 gap 3 is fixed upstream, so this is
    // read rather than refused.
    let relationships_at = format!("{at}.relationships");
    for (position, relationship) in ctx.array_field("relationships")?.iter().enumerate() {
        records.push(DomainPackageRecord::Relationship(read_relationship(
            package,
            node,
            relationship,
            &format!("{relationships_at}[{position}]"),
            position,
        )?));
    }
    Ok(())
}

/// Reads a `RECORD_VALUE_TYPE` type (FR-208-AC-4) into a
/// [`RecordValueTypeRecord`] plus one [`FieldMemberRecord`] per declared
/// field and authored clause, in declaration order.
///
/// The reader retains authored identity fields and operations so the
/// normalization-stage FR-208 binder can report their semantic refusal after
/// the `normalize.record` charges. A `supertypes` entry naming a type of
/// another meaning refuses `malformed-declaration` at that entry (FR-208-AC-12),
/// one naming no type of the document `dangling_reference`/`unknown-general`,
/// and one naming a record value type preserves declared ancestry for
/// normalization.
/// A well-formed inline relationship is retained for normalization to bind
/// its owner and target meanings; malformed relationship shapes still refuse
/// at their authored member path.
///
/// `type_meanings` maps each type identity of the document to the meaning
/// its `kind` resolves to.
#[allow(
    clippy::too_many_arguments,
    reason = "record intake shares the document's identity context and distinct output collections"
)]
pub(super) fn read_record_value_type(
    package: &str,
    type_value: &Value,
    node: &str,
    at: &str,
    type_meanings: &HashMap<&str, &str>,
    records: &mut Vec<DomainPackageRecord>,
    names: OperationNames,
    pending: &mut Vec<PendingFrame>,
) -> Result<(), ModelRefusal> {
    let ctx = NodeCtx::new(type_value, at);
    let identity_fields = ctx.identity_keys(package, "identityFields")?;
    let supertypes = ctx.identity_keys(package, "supertypes")?;
    for (position, general) in supertypes.iter().enumerate() {
        match type_meanings.get(general.node.as_str()) {
            Some(&meaning::RECORD_VALUE_TYPE) => {}
            Some(other) => {
                return Err(NodeCtx::new(type_value, format!("{at}.supertypes[{position}]"))
                    .malformed(format!(
                        "{} resolves to {other:?}; a record value type generalizes only a record value type",
                        general.node
                    )))
            }
            None => {
                return Err(ModelRefusal {
                    code: Code::DanglingReference,
                    cause: ModelRefusalCause::UnknownGeneral {
                        supertype: declaration_key(package, node),
                        general: general.clone(),
                    },
                    detail: format!(
                        "{at}.supertypes[{position}]: {} names no type of this domain package",
                        general.node
                    ),
                })
            }
        }
    }
    let fields = ctx.array_field("fields")?;
    records.push(DomainPackageRecord::RecordValueType(
        RecordValueTypeRecord {
            key: declaration_key(package, node),
            identity_fields,
            supertypes,
        },
    ));
    let fields_at = format!("{at}.fields");
    for (position, field) in fields.iter().enumerate() {
        records.push(DomainPackageRecord::FieldMember(read_field_member(
            package,
            node,
            field,
            &format!("{fields_at}[{position}]"),
            position,
        )?));
    }
    let operations_at = format!("{at}.operations");
    let operations = ctx.array_field("operations")?;
    if names == OperationNames::Validated {
        refuse_repeated_operation_name(package, operations, &operations_at)?;
    }
    for (position, operation) in operations.iter().enumerate() {
        records.push(DomainPackageRecord::OperationMember(read_operation_member(
            package,
            node,
            &ctx,
            &NodeCtx::new(operation, format!("{operations_at}[{position}]")),
            OperationReceiver::NoObject,
            names,
            pending,
        )?));
    }
    let relationships_at = format!("{at}.relationships");
    for (position, relationship) in ctx.array_field("relationships")?.iter().enumerate() {
        records.push(DomainPackageRecord::Relationship(read_relationship(
            package,
            node,
            relationship,
            &format!("{relationships_at}[{position}]"),
            position,
        )?));
    }
    read_clauses(package, node, &ctx, records)?;
    Ok(())
}

/// Read real clause members without interpreting expression text or languages.
pub(super) fn read_clauses(
    package: &str,
    owner: &str,
    ctx: &NodeCtx<'_>,
    records: &mut Vec<DomainPackageRecord>,
) -> Result<(), ModelRefusal> {
    for (position, value) in ctx.array_field("clauses")?.iter().enumerate() {
        let member = NodeCtx::new(value, format!("{}.clauses[{position}]", ctx.at));
        let identity = member.str_field("identity")?;
        let name = member_identity_name(owner, identity).ok_or_else(|| {
            member.malformed_in("identity", "is not a member of its declared owner")
        })?;
        if member.str_field("clauseId")? != name {
            return Err(member.malformed_in("clauseId", "differs from its identity's member name"));
        }
        records.push(DomainPackageRecord::Clause(ClauseRecord {
            key: declaration_key(package, identity),
            owner: declaration_key(package, owner),
            language: member.str_field("language")?.to_owned(),
            text: member.str_field("text")?.to_owned(),
        }));
    }
    Ok(())
}

/// Namespace data is original-only: it never grants a type or frame role.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-208-AC-8")]
pub(super) fn read_namespace(
    package: &str,
    node: &str,
    ctx: &NodeCtx<'_>,
    type_meanings: &HashMap<&str, &str>,
    records: &mut Vec<DomainPackageRecord>,
) -> Result<(), ModelRefusal> {
    if !ctx.array_field("supertypes")?.is_empty() {
        return Err(unsupported_at(
            ctx.value,
            &ctx.at,
            format!("{}:supertypes", meaning::NAMESPACE),
        ));
    }
    for forbidden in ["fields", "operations", "relationships"] {
        if let Some(member) = ctx.array_field(forbidden)?.first() {
            let at = format!("{}.{forbidden}[0]", ctx.at);
            return Err(NodeCtx::new(member, at)
                .malformed("a namespace owns no field, operation or relationship"));
        }
    }
    if !ctx.array_field("identityFields")?.is_empty() {
        return Err(ctx.malformed_in("identityFields", "a namespace has no object identity"));
    }
    for (position, clause) in ctx.array_field("clauses")?.iter().enumerate() {
        let member = NodeCtx::new(clause, format!("{}.clauses[{position}]", ctx.at));
        if member.str_field("language")? == "filament" {
            return Err(unsupported_at(
                clause,
                &member.at,
                format!("{}:clauses", meaning::NAMESPACE),
            ));
        }
    }
    let members = ctx.identity_keys(package, "members")?;
    if members.is_empty() {
        return Err(ctx.malformed_in("members", "a namespace has one or more members"));
    }
    for (position, member) in members.iter().enumerate() {
        let at = NodeCtx::new(ctx.value, format!("{}.members[{position}]", ctx.at));
        match type_meanings.get(member.node.as_str()) {
            Some(&meaning::NAMESPACE) => {
                return Err(at.malformed("a namespace cannot contain a namespace"));
            }
            Some(_) => {}
            None => {
                return Err(ModelRefusal {
                    code: Code::DanglingReference,
                    cause: ModelRefusalCause::UnknownMember {
                        record: declaration_key(package, node),
                        member: member.clone(),
                    },
                    detail: format!(
                        "{}: names no type of this domain package: {}",
                        at.at, member.node
                    ),
                });
            }
        }
    }
    let mut vocabulary = Vec::new();
    for (position, value) in ctx.array_field("vocabulary")?.iter().enumerate() {
        let term = NodeCtx::new(value, format!("{}.vocabulary[{position}]", ctx.at));
        let name = term.str_field("term")?;
        if name.is_empty() {
            return Err(term.malformed_in("term", "must be non-empty"));
        }
        vocabulary.push(NamespaceTerm {
            term: name.to_owned(),
            doc: term.str_field("doc")?.to_owned(),
            origin: value
                .get("origin")
                .ok_or_else(|| term.malformed_in("origin", "missing"))?
                .clone(),
        });
    }
    records.push(DomainPackageRecord::Namespace(NamespaceRecord {
        key: declaration_key(package, node),
        members,
        vocabulary,
    }));
    read_clauses(package, node, ctx, records)
}

/// Reads the plain-scalar shape of a `VALUE_TYPE` type (FR-056's
/// `value-type/v1` scalar reader) into a [`ScalarTypeRecord`]:
/// [`ScalarTypeRecord`]'s own narrow bound-integer slice, not a general
/// scalar type system. The pinned `agent-ix-semantic-ir` also binds
/// `value-type/v1` to a record-shaped form (a non-empty `fields`); that
/// shape names no scalar at all and is never routed here -- see
/// [`read_type_node`]'s own dispatch, which sends it to the generic
/// known-but-unsupported bucket instead.
///
/// The wire's own `scalar` member names the bound native scalar
/// (`agent-ix-semantic-ir`'s closed `SCALARS` set); `"integer"` resolves to
/// FSL's bounded integer domain. An alias-shaped value construct instead
/// carries a native `target` and is read as that distinct native domain. Its
/// `constraints[]` carry the integer domain as `min`/`max` entries
/// (`agent-ix-semantic-ir`'s own closed constraint-keyword vocabulary), each
/// naming a numeric `operands.value` -- read structurally from those typed
/// fields, never by parsing a rendered `Int[lo,hi]` string. Missing bounds use
/// the JCS-safe integer range; declared inclusive and exclusive bounds narrow
/// that range.
///
/// **Unsupported vs. malformed.** A shape this reader's own narrow slice
/// cannot hold -- a scalar keyword other than `"integer"` or a constraint
/// keyword this integer slice has no case for -- refuses `unsupported_construct`:
/// a real, schema-valid form this reader does not implement yet, not a defect
/// in the document. A shape that is wrong regardless of what this reader
/// implements -- an `operations`/`relationships`/`supertypes` member on a
/// scalar, a constraint keyword given twice, a non-numeric bound, or `lower`
/// greater than `upper` -- refuses
/// `invalid_model_binding`/`malformed-declaration`. Members this reader has
/// no use for at all (`variants`, `clauses`, `abstract`, ...) are read by no
/// reader and left alone, same as for every other construct kind's own
/// irrelevant members -- only the members a value type could plausibly
/// carry structure through (`operations`/`relationships`/`supertypes`) are
/// checked so they are never silently dropped.
#[ix_trace_rs::string_edge]
fn read_value_type(
    package: &str,
    type_value: &Value,
    node: &str,
    at: &str,
) -> Result<ScalarTypeRecord, ModelRefusal> {
    let ctx = NodeCtx::new(type_value, at);
    if let Some(operation) = ctx.array_field("operations")?.first() {
        let operation_at = format!("{at}.operations[0]");
        return Err(unsupported_at(
            operation,
            &operation_at,
            format!("{}:operations", meaning::VALUE_TYPE),
        ));
    }
    if let Some(relationship) = ctx.array_field("relationships")?.first() {
        return Err(NodeCtx::new(relationship, format!("{at}.relationships[0]"))
            .malformed("a value type owns no relationship"));
    }
    if let Some(supertype) = ctx.array_field("supertypes")?.first() {
        return Err(NodeCtx::new(supertype, format!("{at}.supertypes[0]"))
            .malformed("a value type declares no supertype"));
    }
    if let Some(target) = type_value.get("target").and_then(Value::as_str) {
        if type_value.get("scalar").is_some() {
            return Err(ctx.malformed_in("scalar", "a native-target value type declares no scalar"));
        }
        let value_type = read_value_type_ref(package, &ctx, target, false)?;
        let ValueTypeRef::Native(native) = value_type else {
            return Err(ctx.malformed_in("target", "an FSL value alias names a native value type"));
        };
        if native == NativeValueType::Decimal && type_value.get("decimal").is_some() {
            return Err(ctx.malformed_in(
                "decimal",
                "DECIMAL_POLICY_CONFLICT: a value type bound to native Decimal by target carries no policy",
            ));
        }
        if let Some(constraint) = ctx.array_field("constraints")?.first() {
            return Err(
                NodeCtx::new(constraint, format!("{at}.constraints[0]")).malformed_in(
                    "keyword",
                    "a native-target value type carries no constraint",
                ),
            );
        }
        return Ok(ScalarTypeRecord {
            key: declaration_key(package, node),
            domain: ScalarValueDomain::Native(native),
        });
    }
    let scalar = ctx.str_field("scalar")?;
    if scalar != "rational" && type_value.get("unit").is_some() {
        return Err(ctx.malformed_in("unit", "unit is supported only by a rational value type"));
    }
    if scalar == "string" {
        return read_text_value_type(package, node, &ctx, at);
    }
    if scalar == "rational" {
        return read_rational_value_type(package, node, &ctx, at);
    }
    if scalar == "decimal" {
        return Ok(ScalarTypeRecord {
            key: declaration_key(package, node),
            domain: ScalarValueDomain::Decimal(read_decimal_value_type(node, &ctx, at, None)?),
        });
    }
    if scalar != "integer" {
        return Err(unsupported_at(
            type_value,
            at,
            format!("{}:scalar={scalar}", meaning::VALUE_TYPE),
        ));
    }
    let constraints = ctx.array_field("constraints")?;
    // FCD FR-144's unbounded integer subject is still an FSL integer domain: the
    // shared wire reader admits only values through the JCS-safe range before
    // this model reader sees them. Use that range only for an absent side;
    // an explicit bound replaces its side and any second bound on that side
    // further narrows it.
    const SAFE_INTEGER_BOUND: i128 = 9_007_199_254_740_991;
    let mut lower: Option<i128> = None;
    let mut upper: Option<i128> = None;
    let mut seen = std::collections::BTreeSet::new();
    for (position, constraint) in constraints.iter().enumerate() {
        let constraint_at = format!("{at}.constraints[{position}]");
        let constraint_ctx = NodeCtx::new(constraint, constraint_at.clone());
        let keyword = constraint_ctx.str_field("keyword")?;
        if !seen.insert(keyword) {
            return Err(
                constraint_ctx.malformed_in("keyword", format!("{keyword:?} is declared twice"))
            );
        }
        let bound = || {
            let operand = constraint
                .get("operands")
                .and_then(|operands| operands.get("value"))
                .ok_or_else(|| {
                    constraint_ctx.malformed_in("operands.value", "missing or not an integer")
                })?;
            bound_operand(operand, keyword).map_err(|reason| constraint_ctx.malformed(reason))
        };
        match keyword {
            "min" => {
                let value = bound()?;
                lower = Some(lower.map_or(value, |current| current.max(value)));
            }
            "exclusiveMin" => {
                let value = bound()?;
                let next = value.checked_add(1).ok_or_else(|| {
                    constraint_ctx
                        .malformed_in("exclusiveMin", "bound has no representable successor")
                })?;
                lower = Some(lower.map_or(next, |current| current.max(next)));
            }
            "max" => {
                let value = bound()?;
                upper = Some(upper.map_or(value, |current| current.min(value)));
            }
            "exclusiveMax" => {
                let value = bound()?;
                let previous = value.checked_sub(1).ok_or_else(|| {
                    constraint_ctx
                        .malformed_in("exclusiveMax", "bound has no representable predecessor")
                })?;
                upper = Some(upper.map_or(previous, |current| current.min(previous)));
            }
            other => {
                return Err(unsupported_at(
                    constraint,
                    &constraint_at,
                    format!("{}:constraints:{other}", meaning::VALUE_TYPE),
                ));
            }
        }
    }
    let lower = lower.unwrap_or(-SAFE_INTEGER_BOUND);
    let upper = upper.unwrap_or(SAFE_INTEGER_BOUND);
    if lower > upper {
        return Err(ctx.malformed_in(
            "constraints",
            format!("lower bound {lower} is greater than upper bound {upper}"),
        ));
    }
    Ok(ScalarTypeRecord {
        key: declaration_key(package, node),
        domain: ScalarValueDomain::Integer { lower, upper },
    })
}

/// FR-506: the Contract IR text ceiling, in scalars. A Text value type whose
/// `maxLength` exceeds it is refused whatever the caller's limits.
const TEXT_MAX_LENGTH_CEILING: u64 = 1_048_576;

/// A `value-type/v1` whose `scalar` is `string` as a Text value type
/// (FR-056's Text paragraph): `constraints` hold a `minLength`, a `maxLength`
/// and a `format` named `text-profile:<profile>`, each once. The first defect
/// refuses in the paragraph's order: a constraint outside those three or a
/// `format` that is no text profile; a keyword given twice; no `format`; no
/// `minLength`, then no `maxLength`. A profile outside the six or bounds
/// outside `0 <= min <= max` read as [`ScalarValueDomain::UncheckedText`].
#[implements("FR-056-AC-11")]
#[ix_trace_rs::string_edge]
fn read_text_value_type(
    package: &str,
    node: &str,
    ctx: &NodeCtx<'_>,
    at: &str,
) -> Result<ScalarTypeRecord, ModelRefusal> {
    const PROFILE_PREFIX: &str = "text-profile:";
    let form =
        |what: String| unsupported_at(ctx.value, at, format!("{}:{what}", meaning::VALUE_TYPE));
    // A refusal at the value type, the constraint's location its member.
    let at_constraint = |constraint_at: &str, what: &str| {
        unsupported_member(
            ctx.value,
            at,
            MemberPath::from_document_location(constraint_at),
            format!("{}:{what}", meaning::VALUE_TYPE),
        )
    };
    let constraints = ctx.array_field("constraints")?;
    let mut min: Option<&Value> = None;
    let mut max: Option<&Value> = None;
    let mut profile: Option<&str> = None;
    let mut seen = Vec::new();
    for (position, constraint) in constraints.iter().enumerate() {
        let constraint_at = format!("{at}.constraints[{position}]");
        let keyword = NodeCtx::new(constraint, constraint_at.clone()).str_field("keyword")?;
        let operands = constraint.get("operands");
        match keyword {
            "minLength" | "maxLength" => {}
            "format" => {
                let name = operands
                    .and_then(|operands| operands.get("name"))
                    .and_then(Value::as_str)
                    .and_then(|name| name.strip_prefix(PROFILE_PREFIX));
                if name.is_none() {
                    return Err(at_constraint(&constraint_at, "constraints:format"));
                }
            }
            other => {
                return Err(at_constraint(
                    &constraint_at,
                    &format!("constraints:{other}"),
                ));
            }
        }
        seen.push((keyword, constraint_at, operands));
    }
    let mut taken = std::collections::BTreeSet::new();
    for (keyword, constraint_at, operands) in &seen {
        if !taken.insert(*keyword) {
            // At the value type, the constraint's `keyword` member the path.
            return Err(malformed_member(
                ctx.value,
                at,
                MemberPath::from_document_location(constraint_at).child("keyword"),
                format_args!("keyword: {keyword:?} is declared twice"),
            ));
        }
        match *keyword {
            "minLength" => min = operands.and_then(|operands| operands.get("value")),
            "maxLength" => max = operands.and_then(|operands| operands.get("value")),
            _ => {
                profile = operands
                    .and_then(|operands| operands.get("name"))
                    .and_then(Value::as_str)
                    .and_then(|name| name.strip_prefix(PROFILE_PREFIX));
            }
        }
    }
    let Some(profile_name) = profile else {
        return Err(form("profile".to_owned()));
    };
    let bound = |keyword: &'static str, operand: Option<&Value>| {
        let missing = || ctx.malformed_in("constraints", format!("{keyword}: missing"));
        let operand = operand.ok_or_else(missing)?;
        bound_operand(operand, keyword)
            .ok()
            .and_then(|value| u64::try_from(value).ok())
            .ok_or_else(|| {
                ctx.malformed_in(
                    "constraints",
                    format!("{keyword}: not a non-negative integer"),
                )
            })
    };
    let min = bound("minLength", min)?;
    let max = bound("maxLength", max)?;
    if max > TEXT_MAX_LENGTH_CEILING {
        return Err(form(format!(
            "maxLength={max} exceeds the Contract IR text ceiling {TEXT_MAX_LENGTH_CEILING}"
        )));
    }
    // A profile outside the six or bounds outside `0 <= min <= max` read: the
    // value type has no checked type and a member it types refuses at field
    // typing (FSpec FR-322-AC-44, TC-280 MA-14 and MA-15).
    let domain = match TextProfile::from_code(profile_name)
        .and_then(|profile| TextType::new(min, max, profile).ok())
    {
        Some(text) => ScalarValueDomain::Text(text),
        None => ScalarValueDomain::UncheckedText {
            min,
            max,
            profile: profile_name.to_owned(),
        },
    };
    Ok(ScalarTypeRecord {
        key: declaration_key(package, node),
        domain,
    })
}

/// FR-505's bounded exact Rational value type. The validation passes are
/// deliberately separate: malformed constraint shape and applicability are
/// reported before missing keys, missing keys before operand shape, and all
/// constraints before the optional unit member.
#[ix_trace_rs::string_edge]
fn read_rational_value_type(
    package: &str,
    node: &str,
    ctx: &NodeCtx<'_>,
    at: &str,
) -> Result<ScalarTypeRecord, ModelRefusal> {
    const KEYWORDS: [&str; 4] = [
        "minNumerator",
        "maxNumerator",
        "minDenominator",
        "maxDenominator",
    ];

    let read_unit = || match ctx.value.get("unit") {
        None => Ok(None),
        Some(Value::String(reference)) => {
            let Some(name) = reference.strip_prefix("ix://filament/unit/") else {
                return Err(ctx.malformed_in("unit", "expected ix://filament/unit/<name>"));
            };
            if name.is_empty() || name.contains('/') {
                return Err(ctx.malformed_in("unit", "expected ix://filament/unit/<name>"));
            }
            Ok(Some(name.to_owned()))
        }
        Some(_) => Err(ctx.malformed_in("unit", "expected ix://filament/unit/<name>")),
    };

    let constraints = ctx.array_field("constraints")?;
    if constraints.is_empty() {
        return Ok(ScalarTypeRecord {
            key: declaration_key(package, node),
            domain: ScalarValueDomain::Rational {
                domain: None,
                unit: read_unit()?,
            },
        });
    }
    let mut seen = BTreeMap::<&str, (&Value, String)>::new();
    for (position, constraint) in constraints.iter().enumerate() {
        let constraint_at = format!("{at}.constraints[{position}]");
        let constraint_ctx = NodeCtx::new(constraint, constraint_at.clone());
        let keyword = constraint_ctx.str_field("keyword")?;
        if !KEYWORDS.contains(&keyword) {
            return Err(unsupported_member(
                constraint,
                &constraint_at,
                MemberPath::from_document_location(&constraint_at).child("keyword"),
                format!("{}:constraints:{keyword}", meaning::VALUE_TYPE),
            ));
        }
        let applies_to = constraint_ctx.str_field("appliesTo")?;
        if applies_to != node {
            return Err(constraint_ctx.malformed_in(
                "appliesTo",
                format!("{keyword} applies to {applies_to:?}, not this value type"),
            ));
        }
        if seen
            .insert(keyword, (constraint, constraint_at.clone()))
            .is_some()
        {
            return Err(
                constraint_ctx.malformed_in("keyword", format!("{keyword:?} is declared twice"))
            );
        }
    }

    for keyword in KEYWORDS {
        if !seen.contains_key(keyword) {
            return Err(ctx.malformed_in("constraints", format!("{keyword}: missing")));
        }
    }

    let mut bounds = [0_i64; 4];
    for (index, keyword) in KEYWORDS.into_iter().enumerate() {
        let (constraint, constraint_at) = seen
            .get(keyword)
            .expect("all required Rational constraints were checked above");
        let operands = constraint.get("operands");
        let value = operands
            .filter(|operands| {
                operands.is_object() && operands.as_object().is_some_and(|m| m.len() == 1)
            })
            .and_then(|operands| operands.get("value"))
            .and_then(|operand| {
                let exact = bound_operand(operand, keyword).ok()?;
                let value = i64::try_from(exact).ok()?;
                (operand.is_string() || exact.unsigned_abs() <= (1_u128 << 53)).then_some(value)
            });
        let Some(value) = value else {
            return Err(malformed_member(
                constraint,
                constraint_at,
                MemberPath::from_document_location(constraint_at).child("operands"),
                format!(
                    "{keyword}: operands must contain only a safe JSON integer or canonical signed-64 decimal string"
                ),
            ));
        };
        bounds[index] = value;
    }

    let [numerator_min, numerator_max, denominator_min, denominator_max] = bounds;
    if numerator_min > numerator_max || denominator_min < 1 || denominator_min > denominator_max {
        return Err(unsupported_member(
            ctx.value,
            at,
            MemberPath::from_document_location(at).child("constraints"),
            format!(
                "{}:constraints:minNumerator={numerator_min},maxNumerator={numerator_max},minDenominator={denominator_min},maxDenominator={denominator_max}",
                meaning::VALUE_TYPE
            ),
        ));
    }

    let unit = read_unit()?;

    let numerator =
        IntegerInterval::new(Integer::from(numerator_min), Integer::from(numerator_max))
            .map_err(|_| ctx.malformed_in("constraints", "invalid numerator bounds"))?;
    let domain = RationalDomain::new(
        numerator,
        IntegerInterval::new(
            Integer::from(denominator_min),
            Integer::from(denominator_max),
        )
        .map_err(|_| ctx.malformed_in("constraints", "invalid denominator bounds"))?,
    )
    .map_err(|_| ctx.malformed_in("constraints", "denominator lower bound must be positive"))?;

    Ok(ScalarTypeRecord {
        key: declaration_key(package, node),
        domain: ScalarValueDomain::Rational {
            domain: Some(domain),
            unit,
        },
    })
}

/// Why a scalar bound operand is refused.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub(crate) enum BoundOperandError {
    /// The operand is neither a safe JSON integer nor a string.
    #[error("operands.value: missing or not an integer")]
    NotAnInteger,
    /// The text is not a canonical decimal integer in the `i128` range.
    #[error(
        "operands.value: {text:?} for keyword {keyword:?} is not a canonical decimal integer in i128::MIN..=i128::MAX"
    )]
    NotCanonical {
        /// The written value.
        text: String,
        /// The constraint keyword.
        keyword: String,
    },
}

/// Parse a scalar bound exactly in `i128::MIN..=i128::MAX` (FR-056).
/// The caller admits safe JSON integers through ±2^53 or canonical signed-64
/// decimal strings under FSpec FR-154 / TC-981. `Err` names `keyword` and the
/// written value.
fn bound_operand(operand: &Value, keyword: &str) -> Result<i128, BoundOperandError> {
    if let Some(number) = operand.as_i64() {
        return Ok(i128::from(number));
    }
    let Some(text) = operand.as_str() else {
        return Err(BoundOperandError::NotAnInteger);
    };
    // Canonical: no sign but `-`, no leading zero, no `-0`; so it prints
    // back as it was written.
    match text.parse::<i128>() {
        Ok(value) if value.to_string() == text => Ok(value),
        Ok(_) | Err(_) => Err(BoundOperandError::NotCanonical {
            text: text.to_owned(),
            keyword: keyword.to_owned(),
        }),
    }
}

fn read_component(
    package: &str,
    ctx: &NodeCtx<'_>,
    node: &str,
) -> Result<ComponentRecord, ModelRefusal> {
    // FR-103/SR-722 FND-008: FCD makes `operations` optional on every
    // construct kind (its own `Member::Operations` default), but this
    // reader (and `read_endpoint`/`read_connection`/`read_allocation`
    // alike) has no `OperationMemberRecord` shape for a systems part, so a
    // non-empty `operations` here would otherwise be silently dropped
    // (never queued, never resolved, never refused) once
    // `validate_with_semantic_ir` stops surfacing FCD's own
    // `UNRESOLVED_FRAME_PATH` diagnostic for an unresolved frame on it.
    // Refuse it explicitly instead, the same way [`read_record_value_type`]
    // already refuses an operation on a record value type.
    if let Some(operation) = ctx.array_field("operations")?.first() {
        let operation_at = format!("{}.operations[0]", ctx.at);
        return Err(unsupported_at(
            operation,
            &operation_at,
            format!("{}:operations", meaning::SYSTEMS_PART),
        ));
    }
    let owner = ctx.str_field("owner")?;
    let value_type = ctx.str_field("declaredType")?;
    let multiplicity = ctx.multiplicity("multiplicity")?;
    Ok(ComponentRecord {
        key: declaration_key(package, node),
        owning_type: declaration_key(package, owner),
        value_type: declaration_key(package, value_type),
        multiplicity,
        // FR-152's Part kind is exactly this meaning (`meaning::SYSTEMS_PART`);
        // there is no separate wire capability to read.
        has_part_signature: true,
    })
}

fn read_endpoint(
    package: &str,
    ctx: &NodeCtx<'_>,
    node: &str,
) -> Result<EndpointRecord, ModelRefusal> {
    // See [`read_component`]'s own comment (SR-722 FND-008).
    if let Some(operation) = ctx.array_field("operations")?.first() {
        let operation_at = format!("{}.operations[0]", ctx.at);
        return Err(unsupported_at(
            operation,
            &operation_at,
            format!("{}:operations", meaning::SYSTEMS_PORT),
        ));
    }
    let owner = ctx.str_field("owner")?;
    let value_type = ctx.str_field("interfaceType")?;
    let multiplicity = ctx.multiplicity("multiplicity")?;
    // `agent-ix-semantic-ir`'s own `expect_enum` guarantees `direction`,
    // when present, is one of `in`/`out`/`inout` before this reader sees
    // the document; presence itself is not FCD-guaranteed, so absent stays
    // `None` here. An unrecognized value still refuses rather than aborting
    // the process, so a future FCD pin widening this enum degrades to a
    // refusal, not a crash.
    let direction = match ctx.opt_str_field("direction") {
        Some("in") => Some(PortDirection::In),
        Some("out") => Some(PortDirection::Out),
        Some("inout") => Some(PortDirection::InOut),
        Some(other) => {
            return Err(ctx.malformed_in(
                "direction",
                format!("{other:?} is not a direction this reader recognizes"),
            ));
        }
        None => None,
    };
    Ok(EndpointRecord {
        key: declaration_key(package, node),
        owning_component: declaration_key(package, owner),
        value_type: declaration_key(package, value_type),
        direction,
        multiplicity,
    })
}

#[ix_trace_rs::string_edge]
fn read_connection(
    package: &str,
    ctx: &NodeCtx<'_>,
    node: &str,
) -> Result<RelationshipRecord, ModelRefusal> {
    // See [`read_component`]'s own comment (SR-722 FND-008).
    if let Some(operation) = ctx.array_field("operations")?.first() {
        let operation_at = format!("{}.operations[0]", ctx.at);
        return Err(unsupported_at(
            operation,
            &operation_at,
            format!("{}:operations", meaning::SYSTEMS_CONNECTION),
        ));
    }
    let source_end = ctx
        .value
        .get("sourceEnd")
        .ok_or_else(|| ctx.malformed_in("sourceEnd", "missing"))?;
    let target_end = ctx
        .value
        .get("targetEnd")
        .ok_or_else(|| ctx.malformed_in("targetEnd", "missing"))?;
    let source_type = source_end
        .get("type")
        .and_then(Value::as_str)
        .ok_or_else(|| ctx.malformed_in("sourceEnd.type", "missing or not a string"))?;
    let target_type = target_end
        .get("type")
        .and_then(Value::as_str)
        .ok_or_else(|| ctx.malformed_in("targetEnd.type", "missing or not a string"))?;
    let source_multiplicity = ctx.multiplicity_of(source_end, "sourceEnd.multiplicity")?;
    let target_multiplicity = ctx.multiplicity_of(target_end, "targetEnd.multiplicity")?;
    // `agent-ix-semantic-ir`'s own `expect_enum` guarantees `flowDirection`
    // is one of `source-to-target`/`target-to-source`/`bidirectional` when
    // present, and `str_field` above already refused its absence. An
    // unrecognized value still refuses rather than aborting the process, so
    // a future FCD pin widening this enum degrades to a refusal, not a
    // crash.
    let direction = match ctx.str_field("flowDirection")? {
        "source-to-target" => RelationshipDirection::SourceToTarget,
        "target-to-source" => RelationshipDirection::TargetToSource,
        "bidirectional" => RelationshipDirection::Bidirectional,
        other => {
            return Err(ctx.malformed_in(
                "flowDirection",
                format!("{other:?} is not a direction this reader recognizes"),
            ));
        }
    };
    Ok(RelationshipRecord {
        key: declaration_key(package, node),
        declared_at: None,
        source: RelationshipEnd {
            type_identity: declaration_key(package, source_type),
            // `ConnectionEnd` (FCD's wire shape for a Connection node's
            // ends) carries no `role` member at all -- not merely an absent
            // optional one -- so this end never has one to preserve.
            role: None,
            multiplicity: Some(source_multiplicity),
        },
        target: RelationshipEnd {
            type_identity: declaration_key(package, target_type),
            role: None,
            multiplicity: Some(target_multiplicity),
        },
        direction,
    })
}

/// Reads a type's own inline `relationships[]` entry (model-complete.md's
/// Relationships row: each end names an object type or a process, carries
/// a role and a multiplicity with `lower <= upper`, and `direction` is the
/// full `source-to-target`/`target-to-source`/`bidirectional`/`undirected`
/// vocabulary) into a [`RelationshipRecord`].
///
/// Distinct from [`read_connection`]: a Connection node's ends carry no
/// `role` at all, and its direction lives under `flowDirection`, restricted
/// to `source-to-target`/`target-to-source`/`bidirectional` -- never
/// `undirected`. This shape's own member is `direction`, not
/// `flowDirection`; the two are never conflated.
#[ix_trace_rs::string_edge]
fn read_relationship(
    package: &str,
    owner_identity: &str,
    relationship: &Value,
    at: &str,
    position: usize,
) -> Result<RelationshipRecord, ModelRefusal> {
    let ctx = NodeCtx::new(relationship, at.to_owned());
    let node = ctx.str_field("identity")?;
    // FR-154's relationship slot uses the published Semantic IR identity
    // `ix://<package>/relationship/<Name>-<verb>-<TargetName>`. This member
    // form is distinct from the owner/name identity used by fields and
    // operations; accept only the package-owned relationship slot here.
    let package_identity = owner_identity
        .rsplit_once('/')
        .map_or(owner_identity, |(package, _)| package);
    let canonical_prefix = format!("{package_identity}/relationship/");
    let valid_identity = node
        .strip_prefix(&canonical_prefix)
        .is_some_and(|name| !name.is_empty() && !name.contains('/'));
    if !valid_identity {
        return Err(ctx.malformed_in(
            "identity",
            format!("{node:?} is not {package_identity}/relationship/<Name>-<verb>-<TargetName>"),
        ));
    }
    // FR-056-AC-5's other half: "a relationship member with no ... source
    // span refuses `malformed-declaration`".
    let (_, span) = node_span(relationship);
    if span.is_none() {
        return Err(ctx.malformed_in(
            "origin.source",
            "missing; a relationship member with no source span refuses (FR-056-AC-5)",
        ));
    }
    let source = read_relationship_end(package, &ctx, "sourceEnd")?;
    let target = read_relationship_end(package, &ctx, "targetEnd")?;
    // `agent-ix-semantic-ir`'s own `expect_enum` guarantees `direction` is
    // one of the four `RelationshipDirection` variants when present, and
    // `str_field` above already refused its absence; an unrecognized value
    // still refuses rather than aborting the process, so a future FCD pin
    // widening this enum degrades to a refusal, not a crash.
    let direction = match ctx.str_field("direction")? {
        "source-to-target" => RelationshipDirection::SourceToTarget,
        "target-to-source" => RelationshipDirection::TargetToSource,
        "bidirectional" => RelationshipDirection::Bidirectional,
        "undirected" => RelationshipDirection::Undirected,
        other => {
            return Err(ctx.malformed_in(
                "direction",
                format!("{other:?} is not a direction this reader recognizes"),
            ));
        }
    };
    Ok(RelationshipRecord {
        key: declaration_key(package, node),
        declared_at: Some(DeclaredSlot {
            owner: declaration_key(package, owner_identity),
            index: position,
        }),
        source,
        target,
        direction,
    })
}

/// One `sourceEnd`/`targetEnd` of a [`read_relationship`] node:
/// `{role, multiplicity, type}`. `role` is required on `sourceEnd` and
/// optional on `targetEnd` (`agent-ix-semantic-ir`'s own
/// `relationshipSourceEnd`/`relationshipTargetEnd` schemas), so it is read
/// as present-or-absent here rather than assumed on both ends.
fn read_relationship_end(
    package: &str,
    ctx: &NodeCtx<'_>,
    field: &'static str,
) -> Result<RelationshipEnd, ModelRefusal> {
    let end = ctx
        .value
        .get(field)
        .ok_or_else(|| ctx.malformed_in(field, "missing"))?;
    let type_ref = end
        .get("type")
        .and_then(Value::as_str)
        .ok_or_else(|| ctx.malformed_in(&format!("{field}.type"), "missing or not a string"))?;
    let role = end.get("role").and_then(Value::as_str).map(str::to_owned);
    let multiplicity = ctx.multiplicity_of(end, &format!("{field}.multiplicity"))?;
    Ok(RelationshipEnd {
        type_identity: declaration_key(package, type_ref),
        role,
        multiplicity: Some(multiplicity),
    })
}

fn read_allocation(
    package: &str,
    ctx: &NodeCtx<'_>,
    node: &str,
) -> Result<AllocationRecord, ModelRefusal> {
    // See [`read_component`]'s own comment (SR-722 FND-008).
    if let Some(operation) = ctx.array_field("operations")?.first() {
        let operation_at = format!("{}.operations[0]", ctx.at);
        return Err(unsupported_at(
            operation,
            &operation_at,
            format!("{}:operations", meaning::SYSTEMS_ALLOCATION),
        ));
    }
    // model-complete.md:335: an Allocation names a source element and a
    // target element, and nothing else -- no multiplicity, no direction.
    let source = ctx.str_field("sourceElement")?;
    let target = ctx.str_field("targetElement")?;
    Ok(AllocationRecord {
        key: declaration_key(package, node),
        source_element: declaration_key(package, source),
        target_element: declaration_key(package, target),
    })
}

#[ix_trace_rs::string_edge]
fn read_population(
    package: &str,
    ctx: &NodeCtx<'_>,
    node: &str,
    meanings: &HashMap<(String, String), String>,
) -> Result<PopulationRecord, ModelRefusal> {
    // `agent-ix-semantic-ir`'s own `POPULATION_MEMBERS` requires `kind`
    // present with a shape `construct_kind` validates; `kind_key` still
    // refuses a shape that guarantee missed. The meaning resolution is FSL's
    // own: `kind` must resolve to POPULATION, not merely to some constructs
    // entry.
    let (module, name) = ctx.kind_key()?;
    match meanings.get(&(module.to_owned(), name.to_owned())) {
        Some(resolved) if resolved == meaning::POPULATION => {}
        Some(other) => {
            return Err(ctx.malformed_in(
                "kind",
                format!("resolves to {other:?}, not {:?}", meaning::POPULATION),
            ));
        }
        None => return Err(ctx.malformed_in("kind", "names no constructs[] entry")),
    }
    let member_types = ctx.identity_keys(package, "members")?;
    // A native value-type identity (`ix://filament/native/<Name>`) is a
    // well-formed `ix://<owner>/<name>` string to `agent-ix-semantic-ir`
    // (it has no concept of "native" at all), but FSpec's own population
    // Members row admits only object types or processes -- FSL's own,
    // stricter check.
    if let Some(native_member) = member_types
        .iter()
        .find(|member| member.node.starts_with(native::PREFIX))
    {
        return Err(ctx.malformed_in(
            "members",
            format!(
                "{:?} names a native value type, not an object type or process",
                native_member.node
            ),
        ));
    }
    // `POPULATION_MEMBERS` requires `extent` present, and `expect_enum`
    // guarantees it is `closed` or `open` when present. An unrecognized
    // value still refuses rather than aborting the process, so a future FCD
    // pin widening this enum degrades to a refusal, not a crash.
    let extent = match ctx.str_field("extent")? {
        "closed" => Extent::Closed,
        "open" => Extent::Open,
        other => {
            return Err(ctx.malformed_in(
                "extent",
                format!("{other:?} is not closed/open, the only extents this reader recognizes"),
            ));
        }
    };
    // FR-150: the `symmetric` marker is optional and Boolean; absent is
    // `false`. A non-Boolean value refuses rather than reading as `false`.
    let symmetric = match ctx.value.get("symmetric") {
        None => false,
        Some(Value::Bool(symmetric)) => *symmetric,
        Some(_) => return Err(ctx.malformed_in("symmetric", "not a Boolean")),
    };
    Ok(PopulationRecord {
        key: declaration_key(package, node),
        member_types,
        extent,
        symmetric,
    })
}

/// The `{module, name} -> meaning` lookup a document's own `constructs[]`
/// table states (FR-208): the sole legitimate way a type's `kind` resolves
/// to what it IS.
fn meaning_index(document: &Value) -> Result<HashMap<(String, String), String>, ModelRefusal> {
    // `agent-ix-semantic-ir`'s own top-level `IR_MEMBERS` requires
    // `constructs` present, `CONSTRUCT_ENTRY_MEMBERS` requires each entry's
    // `kind`/`construct` present, `construct_kind` validates `kind.module`/
    // `kind.name` are strings, and `DECLARATION_REQUIRED` guarantees
    // `construct.meaning` is a string -- all before this reader sees the
    // document. Each is still checked here, so a dependency pin that stops
    // guaranteeing one refuses the document rather than panicking.
    let constructs = document
        .get("constructs")
        .and_then(Value::as_array)
        .ok_or_else(|| {
            malformed_member(
                document,
                "$",
                MemberPath::new(MemberRoot::Package).name("constructs"),
                "constructs: missing or not an array",
            )
        })?;
    let mut index = HashMap::with_capacity(constructs.len());
    for (position, entry) in constructs.iter().enumerate() {
        let ctx = NodeCtx::new(entry, format!("$.constructs[{position}]"));
        let (module, name) = ctx.kind_key()?;
        let meaning = entry
            .get("construct")
            .and_then(|construct| construct.get("meaning"))
            .and_then(Value::as_str)
            .ok_or_else(|| {
                ctx.malformed_member(
                    MemberPath::new(MemberRoot::Constructs).name("meaning"),
                    "construct.meaning: missing or not a string",
                )
            })?;
        index.insert((module.to_owned(), name.to_owned()), meaning.to_owned());
    }
    Ok(index)
}

/// Reads a `VARIANT_TYPE` type (FR-056 "Variant types") into one
/// [`EnumRecord`] and one [`VariantRecord`] per case.
///
/// `shape` is the `shape` of the type's own construct. Every defect of the
/// type is reported, not only the first (FR-154: every failing check of one
/// node), in member-path order: the construct shape (`TypeDefinition.kind`),
/// the empty `variants` list, then each case in turn -- a repeated name
/// (`variants[i]`), then its `identity`, `origin` and `payloadType`. Records
/// are emitted in ascending case-name byte order, so the document's
/// `variants` order changes no record.
#[ix_trace_rs::string_edge]
pub(super) fn read_variant_type(
    package: &str,
    type_value: &Value,
    node: &str,
    at: &str,
    shape: Option<&str>,
    types: &TypeSets<'_, '_>,
    records: &mut Vec<DomainPackageRecord>,
) -> Result<(), Refusals> {
    let TypeSets {
        meanings: type_meanings,
        unbounded_rationals,
    } = types;
    let ctx = NodeCtx::new(type_value, at);
    let mut refusals = Vec::new();
    if shape != Some("enumeration") {
        refusals.push(ctx.malformed_in("kind", "a variant type's construct has shape enumeration"));
    }
    let variants = ctx.array_field("variants")?;
    if variants.is_empty() {
        refusals.push(ctx.malformed_in("variants", "a variant type declares one or more cases"));
    }
    let owner = declaration_key(package, node);
    let Some(artifact) = type_identity_segment(package, node) else {
        return Err(refused_after(
            refusals,
            ctx.malformed("identity: has no artifact id"),
        ));
    };
    let mut cases = Vec::with_capacity(variants.len());
    let mut first_of: HashMap<&str, (usize, &str)> = HashMap::new();
    for (position, case) in variants.iter().enumerate() {
        let case_at = format!("{at}.variants[{position}]");
        let case_ctx = NodeCtx::new(case, case_at.clone());
        let (name, identity) = match (case_ctx.str_field("name"), case_ctx.str_field("identity")) {
            (Ok(name), Ok(identity)) => (name, identity),
            (name, identity) => {
                refusals.extend(name.err());
                refusals.extend(identity.err());
                continue;
            }
        };
        if let Some(&(first, first_identity)) = first_of.get(name) {
            if identity == first_identity {
                // One identity declared twice: the reader's own
                // `duplicate_identities` diagnostic is retained for it
                // (FR-056's reader-first rule), so no second case is read.
                continue;
            }
            refusals.push(ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::ConflictingBinding {
                    key: owner.clone(),
                    member: Some(
                        MemberPath::type_definition()
                            .name("variants")
                            .index(position),
                    ),
                },
                detail: format!(
                    "{case_at}: TypeDefinition.variants[{position}]: case {name:?} repeats \
                     variants[{first}]; the cases share one variant export key"
                ),
            });
            continue;
        } else {
            first_of.insert(name, (position, identity));
        }
        let minted = agent_ix_extraction_frontend::slug(name)
            .is_ok_and(|slug| identity == format!("ix://{package}/variant/{artifact}-{slug}"));
        if !minted {
            refusals.push(case_ctx.malformed_member(
                MemberPath::new(MemberRoot::Variant).name("identity"),
                format!("identity: {identity:?} is not the case's minted variant/<Name>-<value>"),
            ));
        }
        if node_span(case).1.is_none() {
            refusals.push(
                ctx.malformed_member(
                    MemberPath::type_definition()
                        .name("variants")
                        .index(position)
                        .name("origin"),
                    format!(
                        "variants[{position}].origin: a variant case with no source span refuses"
                    ),
                ),
            );
        }
        let payload_type = match case.get("payloadType") {
            None => None,
            Some(value) => match value.as_str() {
                Some(type_ref) => {
                    let case_ctx = NodeCtx::new(case, case_at.clone());
                    match read_value_type_ref(package, &case_ctx, type_ref, true) {
                        Ok(value_type)
                            if variant_payload_is_value_type(&value_type, type_meanings)
                                && !names_unbounded_rational(&value_type, unbounded_rationals) =>
                        {
                            Some(value_type)
                        }
                        Ok(_) => {
                            refusals.push(unsupported_member(
                                case,
                                &case_at,
                                MemberPath::new(MemberRoot::Variant).name("payloadType"),
                                format!("{}:payloadType", meaning::VARIANT_TYPE),
                            ));
                            None
                        }
                        Err(refusal) => {
                            refusals.push(unsupported_member(
                                case,
                                &case_at,
                                MemberPath::new(MemberRoot::Variant).name("payloadType"),
                                format!(
                                    "{}:payloadType ({})",
                                    meaning::VARIANT_TYPE,
                                    refusal.detail
                                ),
                            ));
                            None
                        }
                    }
                }
                None => {
                    refusals.push(unsupported_member(
                        case,
                        &case_at,
                        MemberPath::new(MemberRoot::Variant).name("payloadType"),
                        format!("{}:payloadType", meaning::VARIANT_TYPE),
                    ));
                    None
                }
            },
        };
        cases.push((name, identity, payload_type, position));
    }
    if let Ok(found) = Refusals::try_from(refusals) {
        return Err(found);
    }
    cases.sort_by(|left, right| left.0.cmp(right.0));
    records.push(DomainPackageRecord::Enum(EnumRecord {
        key: owner.clone(),
        name: artifact.to_owned(),
        members: cases
            .iter()
            .map(|(name, _, _, _)| (*name).to_owned())
            .collect(),
    }));
    for (name, identity, payload_type, position) in cases {
        records.push(DomainPackageRecord::Variant(VariantRecord {
            key: declaration_key(package, identity),
            owner: owner.clone(),
            case: name.to_owned(),
            payload_type,
            position,
        }));
    }
    Ok(())
}

/// Reads a `TUPLE_VALUE_TYPE` definition into its type declaration and one
/// ordinal position record per ordered position (FR-208-AC-19).
#[ix_trace_rs::string_edge]
pub(super) fn read_tuple_value_type(
    package: &str,
    type_value: &Value,
    node: &str,
    at: &str,
    shape: Option<&str>,
    types: &TypeSets<'_, '_>,
    records: &mut Vec<DomainPackageRecord>,
) -> Result<(), Refusals> {
    let TypeSets {
        meanings: type_meanings,
        unbounded_rationals,
    } = types;
    let ctx = NodeCtx::new(type_value, at);
    let mut refusals = Vec::new();
    if shape != Some("tuple") {
        refusals.push(ctx.malformed_in("kind", "a tuple value type's construct has shape tuple"));
    }
    for member in [
        "fields",
        "identityFields",
        "operations",
        "supertypes",
        "clauses",
    ] {
        if type_value
            .get(member)
            .is_some_and(|value| value.as_array().is_none_or(|members| !members.is_empty()))
        {
            refusals.push(ctx.malformed_in(
                member,
                "a tuple value type is closed and declares no named members or ancestry",
            ));
        }
    }
    let positions = match ctx.array_field("positions") {
        Ok(positions) => positions,
        Err(refusal) => {
            refusals.push(refusal);
            &[]
        }
    };
    if positions.is_empty() {
        refusals.push(ctx.malformed_in("positions", "a tuple has at least one position"));
    }
    let owner = declaration_key(package, node);
    let mut position_records = Vec::with_capacity(positions.len());
    let mut seen = HashMap::new();
    for (ordinal, value) in positions.iter().enumerate() {
        let position_at = format!("{at}.positions[{ordinal}]");
        let position_ctx = NodeCtx::new(value, &position_at);
        let identity = match position_ctx.str_field("identity") {
            Ok(identity) => identity,
            Err(refusal) => {
                refusals.push(refusal);
                continue;
            }
        };
        if let Some(first) = seen.get(identity) {
            refusals.push(ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::ConflictingBinding {
                    key: declaration_key(package, identity),
                    member: Some(
                        MemberPath::type_definition()
                            .name("positions")
                            .index(ordinal),
                    ),
                },
                detail: format!(
                    "{position_at}: positions[{ordinal}] repeats the identity at positions[{first}]"
                ),
            });
            continue;
        }
        seen.insert(identity, ordinal);
        let expected = format!("{node}/p{ordinal}");
        if identity != expected {
            refusals.push(position_ctx.malformed_in(
                "identity",
                format!("position {ordinal} has the required ordinal identity {expected:?}"),
            ));
            continue;
        }
        let type_ref = match position_ctx.str_field("typeRef") {
            Ok(type_ref) => type_ref,
            Err(refusal) => {
                refusals.push(refusal);
                continue;
            }
        };
        let value_type = match read_value_type_ref(package, &position_ctx, type_ref, true) {
            Ok(value_type) => value_type,
            Err(refusal) => {
                refusals.push(refusal);
                continue;
            }
        };
        let supported = match &value_type {
            ValueTypeRef::Clock => true,
            ValueTypeRef::Package(_)
                if names_unbounded_rational(&value_type, unbounded_rationals) =>
            {
                false
            }
            ValueTypeRef::Native(_) | ValueTypeRef::Unit(_) => true,
            ValueTypeRef::Resolved(_) => false,
            ValueTypeRef::Package(key) => {
                type_meanings.get(key.node.as_str()).is_none_or(|meaning| {
                    matches!(
                        *meaning,
                        meaning::VALUE_TYPE
                            | meaning::RECORD_VALUE_TYPE
                            | meaning::TUPLE_VALUE_TYPE
                            | meaning::VARIANT_TYPE
                            | meaning::OBJECT_TYPE
                    )
                })
            }
        };
        if !supported {
            refusals.push(
                position_ctx
                    .malformed_in("typeRef", "a tuple position names an admitted value type"),
            );
            continue;
        }
        position_records.push(DomainPackageRecord::TuplePosition(TuplePositionRecord {
            key: declaration_key(package, identity),
            owner: owner.clone(),
            ordinal,
            value_type,
        }));
    }
    if let Ok(found) = Refusals::try_from(refusals) {
        return Err(found);
    }
    records.push(DomainPackageRecord::TupleValueType(TupleValueTypeRecord {
        key: owner,
    }));
    records.extend(position_records);
    Ok(())
}

/// What a tuple or variant reader needs to know of the document's other types.
pub(super) struct TypeSets<'a, 'm> {
    /// Each type identity's meaning.
    pub(super) meanings: &'a HashMap<&'m str, &'m str>,
    /// The unbounded `Rational` value types (FR-505).
    pub(super) unbounded_rationals: &'a std::collections::BTreeSet<String>,
}

/// Whether `value_type` names the unbounded `Rational`: a Rational value type
/// with empty `constraints`, or an alias reaching one (FR-505).
fn names_unbounded_rational(
    value_type: &ValueTypeRef,
    unbounded_rationals: &std::collections::BTreeSet<String>,
) -> bool {
    matches!(value_type, ValueTypeRef::Package(key) if unbounded_rationals.contains(&key.node))
}

/// Whether `payload_type` resolves to an admitted model or native value type
/// or a clock place. A unit is a location,
/// and an unresolved or non-value package meaning is not a union payload type.
fn variant_payload_is_value_type(
    payload_type: &ValueTypeRef,
    type_meanings: &HashMap<&str, &str>,
) -> bool {
    match payload_type {
        ValueTypeRef::Clock => true,
        ValueTypeRef::Unit(_) => false,
        ValueTypeRef::Native(_) => true,
        ValueTypeRef::Resolved(_) => false,
        ValueTypeRef::Package(key) => type_meanings.get(key.node.as_str()).is_some_and(|meaning| {
            matches!(
                *meaning,
                meaning::VALUE_TYPE
                    | meaning::RECORD_VALUE_TYPE
                    | meaning::TUPLE_VALUE_TYPE
                    | meaning::VARIANT_TYPE
                    | meaning::OBJECT_TYPE
            )
        }),
    }
}

/// `earlier` refusals followed by `last`, as the non-empty [`Refusals`].
fn refused_after(mut earlier: Vec<ModelRefusal>, last: ModelRefusal) -> Refusals {
    if earlier.is_empty() {
        return Refusals::new(last, Vec::new());
    }
    let first = earlier.remove(0);
    earlier.push(last);
    Refusals::new(first, earlier)
}

/// FR-505's cross-node rules that need the complete package type graph:
/// member-level constraints cannot restate a Rational type, and a constraint
/// on another value type cannot bind to it from the outside.
fn check_rational_member_constraints(
    types: &[Value],
    rational_types: &std::collections::BTreeSet<String>,
    document: &Value,
    refusals: &mut Vec<ModelRefusal>,
) {
    let units: std::collections::BTreeSet<&str> = document
        .get("units")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|unit| unit.get("name")?.as_str())
        .collect();

    for (type_position, type_value) in types.iter().enumerate() {
        let Some(identity) = type_value.get("identity").and_then(Value::as_str) else {
            continue;
        };
        if type_value.get("scalar").and_then(Value::as_str) == Some("rational") {
            if let Some(unit) = type_value.get("unit").and_then(Value::as_str) {
                if let Some(name) = declared_unit_name(unit) {
                    if !units.contains(name) {
                        let at = format!("$.types[{type_position}]");
                        if let Ok(path) =
                            format!("/types/{type_position}/unit").parse::<JsonPointer>()
                        {
                            refusals.push(ModelRefusal {
                                code: Code::MissingDeclaration,
                                cause: ModelRefusalCause::IntakeMissingDeclaration {
                                    node: identity.to_owned(),
                                    reference: unit.to_owned(),
                                    origin: type_value
                                        .get("origin")
                                        .cloned()
                                        .unwrap_or(Value::Null),
                                    path,
                                    member: MemberPath::type_definition().name("unit"),
                                },
                                detail: format!(
                                    "{at}: TypeDefinition.unit: {unit:?} names no unit"
                                ),
                            });
                        }
                    }
                }
            }
        }

        for (field_position, field) in type_value
            .get("fields")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .enumerate()
        {
            if field
                .get("typeRef")
                .and_then(Value::as_str)
                .is_some_and(|ty| rational_types.contains(ty))
                && field
                    .get("constraints")
                    .and_then(Value::as_array)
                    .is_some_and(|items| !items.is_empty())
            {
                let at = format!("$.types[{type_position}].fields[{field_position}]");
                refusals.push(malformed_member(
                    field,
                    &at,
                    MemberPath::from_document_location(&at).child("constraints"),
                    "a Rational-typed field carries its complete type",
                ));
            }
        }

        for (operation_position, operation) in type_value
            .get("operations")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .enumerate()
        {
            for (parameter_position, parameter) in operation
                .get("params")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .enumerate()
            {
                if parameter
                    .get("typeRef")
                    .and_then(Value::as_str)
                    .is_some_and(|ty| rational_types.contains(ty))
                    && parameter
                        .get("constraints")
                        .and_then(Value::as_array)
                        .is_some_and(|items| !items.is_empty())
                {
                    let at = format!(
                        "$.types[{type_position}].operations[{operation_position}].params[{parameter_position}]"
                    );
                    refusals.push(malformed_member(
                        parameter,
                        &at,
                        MemberPath::from_document_location(&at).child("constraints"),
                        "a Rational-typed parameter carries its complete type",
                    ));
                }
            }
        }
    }
}

/// The `shape` each `constructs[]` entry declares, by its `kind` key.
fn shape_index(document: &Value) -> HashMap<(String, String), String> {
    let entries = document
        .get("constructs")
        .and_then(Value::as_array)
        .map_or(&[][..], Vec::as_slice);
    entries
        .iter()
        .filter_map(|entry| {
            let kind = entry.get("kind")?;
            let shape = entry.get("construct")?.get("shape")?.as_str()?;
            Some((
                (
                    kind.get("module")?.as_str()?.to_owned(),
                    kind.get("name")?.as_str()?.to_owned(),
                ),
                shape.to_owned(),
            ))
        })
        .collect()
}

/// Reads one `types[]` entry, dispatching purely by the `meaning` its `kind`
/// resolves to in the document's own `constructs[]` table (FR-208) -- never
/// by `kind.name`/`kind.module` directly. Checks report in FR-154's own
/// order: the node's own identity form first (the object-id check), then
/// its `kind`/meaning, then the meaning-specific shape.
#[ix_trace_rs::string_edge]
struct TypeNodeReader<'a> {
    package: &'a str,
    raw_types: &'a [Value],
    type_positions: HashMap<String, usize>,
    decimal_type_cache: std::cell::RefCell<HashMap<String, Option<DecimalType>>>,
    meanings: &'a HashMap<(String, String), String>,
    shapes: &'a HashMap<(String, String), String>,
    type_meanings: &'a HashMap<&'a str, &'a str>,
    rational_types: &'a std::collections::BTreeSet<String>,
    /// Rational value types with empty `constraints`, and the aliases that
    /// reach them: the unbounded `Rational`, which a tuple position or a
    /// variant payload cannot carry (FR-505).
    unbounded_rationals: &'a std::collections::BTreeSet<String>,
    semantic: Option<&'a SemanticReadIndex>,
}

/// Records that every identity in `visited` reaches no Decimal, so a later
/// walk through any of them stops at once, and returns that outcome.
fn cache_no_decimal(
    cache: &std::cell::RefCell<HashMap<String, Option<DecimalType>>>,
    visited: Vec<String>,
) -> Option<DecimalType> {
    let mut cache = cache.borrow_mut();
    for identity in visited {
        cache.insert(identity, None);
    }
    None
}

/// Resolve the Decimal type a package declaration contributes to its alias
/// walk. Only scalar `decimal` declarations, policy-carrying aliases of native
/// Decimal, and aliases that reach either form are Decimal subjects; a
/// `target`-bound value type remains an untyped native alias.
#[ix_trace_rs::string_edge]
fn decimal_type_for_identity(
    package: &str,
    types: &[Value],
    type_positions: &HashMap<String, usize>,
    cache: &std::cell::RefCell<HashMap<String, Option<DecimalType>>>,
    identity: &str,
) -> Result<Option<DecimalType>, ModelRefusal> {
    // Alias chains are caller-controlled package data. Walk them iteratively
    // so a valid long chain cannot exhaust the intake stack, and use the
    // document's identity index instead of rescanning `types[]` at each hop.
    let mut path = Vec::new();
    let mut visited = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    let mut current = identity;
    let mut decimal = loop {
        let cached = { cache.borrow().get(current).cloned() };
        if let Some(cached) = cached {
            if let Some(decimal) = cached {
                break decimal;
            }
            return Ok(cache_no_decimal(cache, visited));
        }
        if !seen.insert(current.to_owned()) {
            return Ok(cache_no_decimal(cache, visited));
        }
        visited.push(current.to_owned());
        let Some(position) = type_positions.get(current).copied() else {
            return Ok(cache_no_decimal(cache, visited));
        };
        let type_value = &types[position];
        let at = format!("$.types[{position}]");
        let ctx = NodeCtx::new(type_value, &at);
        let node = ctx.str_field("identity")?;
        if type_value.get("scalar").and_then(Value::as_str) == Some("decimal") {
            let decimal = read_decimal_value_type(node, &ctx, &at, None)?;
            cache
                .borrow_mut()
                .insert(current.to_owned(), Some(decimal.clone()));
            break decimal;
        }
        if type_value.get("kind").and_then(Value::as_str) != Some("alias") {
            return Ok(cache_no_decimal(cache, visited));
        }
        let Some(target) = type_value.get("target").and_then(Value::as_str) else {
            return Ok(cache_no_decimal(cache, visited));
        };
        if target == "ix://filament/native/Decimal" {
            if type_value.get("decimal").is_none() {
                return Ok(cache_no_decimal(cache, visited));
            }
            let decimal = read_decimal_value_type(node, &ctx, &at, None)?;
            cache
                .borrow_mut()
                .insert(current.to_owned(), Some(decimal.clone()));
            break decimal;
        }
        if type_identity_segment(package, target).is_none() {
            return Ok(cache_no_decimal(cache, visited));
        }
        path.push(position);
        current = target;
    };

    for position in path.into_iter().rev() {
        let type_value = &types[position];
        let at = format!("$.types[{position}]");
        let ctx = NodeCtx::new(type_value, &at);
        let node = ctx.str_field("identity")?;
        decimal = read_decimal_value_type(node, &ctx, &at, Some(&decimal))?;
        cache
            .borrow_mut()
            .insert(node.to_owned(), Some(decimal.clone()));
    }
    Ok(Some(decimal))
}

#[ix_trace_rs::string_edge]
#[implements("FR-106-AC-88")]
fn read_type_node(
    reader: &TypeNodeReader<'_>,
    type_value: &Value,
    at: &str,
    pending: &mut Vec<PendingFrame>,
) -> Result<Vec<DomainPackageRecord>, Refusals> {
    let TypeNodeReader {
        package,
        raw_types,
        type_positions,
        decimal_type_cache,
        meanings,
        shapes,
        type_meanings,
        rational_types,
        unbounded_rationals,
        semantic,
    } = reader;
    let ctx = NodeCtx::new(type_value, at);
    let (_, key) = read_type_identity(package, &ctx)?;
    let node = key.node.as_str();
    for (position, constraint) in ctx.array_field("constraints")?.iter().enumerate() {
        if constraint
            .get("appliesTo")
            .and_then(Value::as_str)
            .is_some_and(|applies_to| rational_types.contains(applies_to) && applies_to != node)
        {
            let constraint_at = format!("{at}.constraints[{position}]");
            return Err(malformed_on(
                node,
                constraint,
                &constraint_at,
                MemberPath::from_document_location(&constraint_at).child("appliesTo"),
                "a Rational value type's constraint cannot be carried by another node",
            )
            .into());
        }
    }
    for (position, constraint) in ctx.array_field("constraints")?.iter().enumerate() {
        let Some(applies_to) = constraint.get("appliesTo").and_then(Value::as_str) else {
            continue;
        };
        if applies_to != node
            && decimal_type_for_identity(
                package,
                raw_types,
                type_positions,
                decimal_type_cache,
                applies_to,
            )?
            .is_some()
        {
            let constraint_at = format!("{at}.constraints[{position}]");
            return Err(malformed_on(
                node,
                constraint,
                &constraint_at,
                MemberPath::from_document_location(&constraint_at).child("appliesTo"),
                "a Decimal value type's constraint cannot be carried by another node",
            )
            .into());
        }
    }
    if let Some(semantic) = semantic {
        validate_semantic_option_members(semantic, type_value, at)?;
    }
    if type_value.get("kind").and_then(Value::as_str) == Some("alias")
        && type_value.get("target").and_then(Value::as_str)
            == Some("ix://filament/native/Timestamp")
    {
        if !ctx.array_field("fields")?.is_empty()
            || !ctx.array_field("operations")?.is_empty()
            || !ctx.array_field("relationships")?.is_empty()
            || !ctx.array_field("supertypes")?.is_empty()
            || !ctx.array_field("constraints")?.is_empty()
        {
            return Err(ctx
                .malformed(
                    "a native Timestamp alias declares no fields, operations, relationships, supertypes, or constraints",
                )
                .into());
        }
        return Ok(vec![DomainPackageRecord::ScalarType(ScalarTypeRecord {
            key,
            domain: ScalarValueDomain::Native(NativeValueType::Timestamp),
        })]);
    }
    if type_value.get("kind").and_then(Value::as_str) != Some("map") {
        // FR-154: a type of any other kind declares neither `keys` nor
        // `bound`.
        for extra in ["keys", "bound"] {
            if type_value.get("kind").is_some_and(Value::is_string)
                && type_value.get(extra).is_some()
            {
                return Err(ctx
                    .malformed_in(extra, "only a map type declares this member")
                    .into());
            }
        }
    }
    if type_value.get("kind").and_then(Value::as_str) == Some("reference") {
        for member in [
            "fields",
            "operations",
            "relationships",
            "supertypes",
            "constraints",
        ] {
            if !ctx.array_field(member)?.is_empty() {
                return Err(ctx
                    .malformed_in(member, "a reference type declares no such members")
                    .into());
            }
        }
        let target = ctx.str_field("target")?;
        let target_key =
            type_identity_segment(package, target).map(|_| declaration_key(package, target));
        if semantic.is_some_and(|index| {
            target_key
                .as_ref()
                .is_some_and(|target| index.reference_types.contains(target))
        }) {
            return Err(ctx
                .malformed_in(
                    "target",
                    "a clock reference target is not another reference type",
                )
                .into());
        }
        let target = read_value_type_ref(package, &ctx, target, true)?;
        return Ok(vec![DomainPackageRecord::AliasType(AliasTypeRecord {
            key,
            target,
        })]);
    }
    if type_value.get("kind").and_then(Value::as_str) == Some("alias") {
        if let Some(decimal) =
            decimal_type_for_identity(package, raw_types, type_positions, decimal_type_cache, node)?
        {
            if !ctx.array_field("fields")?.is_empty()
                || !ctx.array_field("operations")?.is_empty()
                || !ctx.array_field("relationships")?.is_empty()
                || !ctx.array_field("supertypes")?.is_empty()
            {
                return Err(ctx
                    .malformed("a Decimal alias declares no fields, operations, relationships or supertypes")
                    .into());
            }
            return Ok(vec![DomainPackageRecord::ScalarType(ScalarTypeRecord {
                key,
                domain: ScalarValueDomain::Decimal(decimal),
            })]);
        }
        // FCD #315: an alias of `ix://filament/native/Clock` or of a unit
        // `ix://filament/unit/<name>` is that type under its own name
        // (FR-230-AC-16, FR-230-AC-17). Its constraints give a clock time
        // bounds and a quantity a domain (FR-230-AC-25, FR-230-AC-26), which
        // this reader does not read yet: filament-exact has no bounded quantity.
        let Some(target) = type_value.get("target").and_then(Value::as_str) else {
            return Err(ctx.malformed_in("target", "missing or not a string").into());
        };
        if rational_types.contains(target) && !ctx.array_field("constraints")?.is_empty() {
            return Err(ctx
                .malformed_in(
                    "constraints",
                    "an alias of a Rational value type carries its complete type",
                )
                .into());
        }
        let target = if target == "ix://filament/native/Clock" {
            ValueTypeRef::Clock
        } else if target.starts_with("ix://filament/unit/") {
            read_value_type_ref(package, &ctx, target, false)?
        } else if target == "ix://filament/native/Decimal" {
            // An alias of native Decimal that declares no policy is an untyped
            // native alias; a member it types has no policy and the validator
            // refuses that member.
            ValueTypeRef::Native(NativeValueType::Decimal)
        } else if type_identity_segment(package, target).is_some()
            && semantic.is_some_and(|index| index.option_inner(target).is_some())
        {
            // FSpec FR-154 permits a value alias of an Option<T>. Keep the
            // alias as a distinct source declaration; projection follows its
            // target through `unaliased`.
            ValueTypeRef::Package(declaration_key(package, target))
        } else if type_identity_segment(package, target).is_some() {
            // An alias of an alias: resolved once every node is read
            // ([`check_alias_chains`]).
            ValueTypeRef::Package(declaration_key(package, target))
        } else {
            return Err(ctx
                .malformed_in(
                    "target",
                    format!("{target:?} is not a clock or a unit this reader aliases"),
                )
                .into());
        };
        if !ctx.array_field("fields")?.is_empty()
            || !ctx.array_field("operations")?.is_empty()
            || !ctx.array_field("relationships")?.is_empty()
            || !ctx.array_field("supertypes")?.is_empty()
        {
            return Err(ctx
                .malformed(
                    "a clock or unit alias declares no fields, operations, relationships or supertypes",
                )
                .into());
        }
        // An alias's `min`/`max` constraints bound the clocks or the
        // quantities it types (FR-230 "Clock constraints on a type", FSpec
        // FR-154 "Unit bounds").
        let bounds = read_value_bounds(package, &ctx, at, node, Some((&key, &target)), &|_| false)?;
        let mut records = vec![DomainPackageRecord::AliasType(AliasTypeRecord {
            key,
            target,
        })];
        records.extend(bounds);
        return Ok(records);
    }
    if type_value.get("kind").and_then(Value::as_str) == Some("sequence") {
        // FCD's core kind `sequence`: the sequence of its `items` (FSpec
        // FR-154). It declares nothing else.
        if !ctx.array_field("fields")?.is_empty()
            || !ctx.array_field("operations")?.is_empty()
            || !ctx.array_field("relationships")?.is_empty()
            || !ctx.array_field("supertypes")?.is_empty()
            || !ctx.array_field("constraints")?.is_empty()
        {
            return Err(ctx
                .malformed(
                    "a sequence type declares no fields, operations, relationships, supertypes, or constraints",
                )
                .into());
        }
        let Some(items) = type_value.get("items").and_then(Value::as_str) else {
            return Err(ctx.malformed_in("items", "missing or not a string").into());
        };
        // A sequence of clocks is a clock collection (FR-230-AC-16).
        let items = read_value_type_ref(package, &ctx, items, true)?;
        return Ok(vec![DomainPackageRecord::SequenceType(
            SequenceTypeRecord { key, items },
        )]);
    }
    if type_value.get("kind").and_then(Value::as_str) == Some("option") {
        // FSpec FR-154: an option wraps one value type. Field presence remains
        // a separate member property, and Option<Clock> is not a value type.
        if !ctx.array_field("fields")?.is_empty()
            || !ctx.array_field("operations")?.is_empty()
            || !ctx.array_field("relationships")?.is_empty()
            || !ctx.array_field("supertypes")?.is_empty()
            || !ctx.array_field("constraints")?.is_empty()
        {
            return Err(ctx
                .malformed(
                    "an option type declares no fields, operations, relationships, supertypes, or constraints",
                )
                .into());
        }
        let inner = semantic
            .and_then(|document| document.option_inner(node))
            .or_else(|| type_value.get("inner").and_then(Value::as_str));
        let Some(inner) = inner else {
            return Err(ctx.malformed_in("inner", "missing or not a string").into());
        };
        let inner = read_value_type_ref(package, &ctx, inner, false).map_err(|mut refusal| {
            // The option contract calls this member `inner`; keep native
            // typeRef resolution errors anchored at that schema path.
            if let ModelRefusalCause::IntakeMalformedDeclaration { member, .. } = &mut refusal.cause
            {
                *member = MemberPath::type_definition().name("inner");
            }
            refusal
        })?;
        return Ok(vec![DomainPackageRecord::OptionType(OptionTypeRecord {
            key,
            inner,
        })]);
    }
    if type_value.get("kind").and_then(Value::as_str) == Some("map") {
        if !ctx.array_field("fields")?.is_empty()
            || !ctx.array_field("operations")?.is_empty()
            || !ctx.array_field("relationships")?.is_empty()
            || !ctx.array_field("supertypes")?.is_empty()
            || !ctx.array_field("constraints")?.is_empty()
        {
            return Err(ctx
                .malformed(
                    "a map type declares no fields, operations, relationships, supertypes, or constraints",
                )
                .into());
        }
        // FR-154 "Map types": a map declares exactly `keys`, `values` and
        // `bound`; it declares no `items`, `inner` or `target`.
        for extra in ["items", "inner", "target"] {
            if type_value.get(extra).is_some() {
                return Err(ctx
                    .malformed_in(extra, "a map type declares no such member")
                    .into());
            }
        }
        let Some(keys) = type_value.get("keys").and_then(Value::as_str) else {
            return Err(ctx.malformed_in("keys", "missing or not a string").into());
        };
        let keys = read_value_type_ref(package, &ctx, keys, true).map_err(|mut refusal| {
            if let ModelRefusalCause::IntakeMalformedDeclaration { member, .. } = &mut refusal.cause
            {
                *member = MemberPath::type_definition().name("keys");
            }
            refusal
        })?;
        // FR-154 "Map types" reports a map's failures in the order extra
        // members, `keys` presence, form, resolution and eligibility, then
        // `values`, then `bound`. Eligibility needs the package's records and
        // is judged once every node is read ([`check_map_types`],
        // [`prefer_key_refusals`]).
        let Some(values) = type_value.get("values").and_then(Value::as_str) else {
            return Err(ctx.malformed_in("values", "missing or not a string").into());
        };
        let values = read_value_type_ref(package, &ctx, values, true)?;
        let (lower, upper) = read_map_bound(&ctx, type_value)?;
        return Ok(vec![DomainPackageRecord::MapType(MapTypeRecord {
            key,
            keys,
            values,
            lower,
            upper,
        })]);
    }
    if !type_value.get("kind").is_some_and(Value::is_object) {
        // Other bare-string core kinds remain outside this reader's declared
        // FR-208 meanings: a `map` has no value type to read as (filament-exact
        // has none). The Timestamp alias above is the explicit native
        // value-type exception required by FR-056-AC-17.
        return Err(ctx
            .malformed_in(
                "kind",
                "a bare-string core kind is not a declared FR-208 meaning",
            )
            .into());
    }
    let (module, name) = ctx.kind_key()?;
    let Some(construct_meaning) = meanings.get(&(module.to_owned(), name.to_owned())) else {
        return Err(ctx
            .malformed_in("kind", "names no constructs[] entry")
            .into());
    };
    // `agent-ix-semantic-ir` binds `VALUE_TYPE` to two wire shapes: a plain
    // scalar (`scalar` + `constraints`, no `fields`) and a record-shaped one
    // (a non-empty `fields`, e.g. its own `value_object`/`event` forms).
    // `read_value_type` claims only the former; a record-shaped node falls
    // through to the generic known-but-unsupported bucket below, the same
    // refusal it got before that reader existed, rather than being routed
    // into the scalar reader's own malformed/missing-declaration checks.
    if construct_meaning.as_str() == meaning::VALUE_TYPE && !ctx.array_field("fields")?.is_empty() {
        return Err(unsupported_at(type_value, at, meaning::VALUE_TYPE).into());
    }
    let mut records = Vec::new();
    // A `min` or `max` on native `Clock`, a unit or an alias of either bounds
    // the package's members whichever node carries it (FR-230 "Clock
    // constraints on a type", FSpec FR-154 "Unit bounds"). A value type reads
    // its own, and a population entry in `types[]` is refused below.
    let carried = || -> Result<Vec<DomainPackageRecord>, ModelRefusal> {
        read_value_bounds(package, &ctx, at, node, None, &|identity| {
            names_bounded_alias(raw_types, type_positions, identity)
        })
    };
    let binding_result = {
        let mut context = super::meaning_dispatch::MeaningBindingContext {
            package,
            type_value,
            node,
            at,
            meanings_by_node: type_meanings,
            unbounded_rationals,
            construct_shape: shapes
                .get(&(module.to_owned(), name.to_owned()))
                .map(String::as_str),
            records: &mut records,
            pending,
        };
        super::meaning_dispatch::bind(construct_meaning, &mut context)
    };
    if let Some(result) = binding_result {
        result?;
        records.extend(carried()?);
        return Ok(records);
    }
    match construct_meaning.as_str() {
        meaning::OBJECT_TYPE => {
            read_object_type(
                package,
                type_value,
                node,
                at,
                ObjectShape::Object,
                &mut records,
                pending,
            )?;
            read_clauses(package, node, &ctx, &mut records)?;
        }
        meaning::SYSTEMS_INTERFACE => {
            read_object_type(
                package,
                type_value,
                node,
                at,
                ObjectShape::Interface,
                &mut records,
                pending,
            )?;
            read_clauses(package, node, &ctx, &mut records)?;
        }
        meaning::VALUE_TYPE => {
            if type_value.get("target").and_then(Value::as_str)
                == Some("ix://filament/native/Clock")
            {
                if type_value.get("scalar").is_some() {
                    return Err(ctx
                        .malformed_in("scalar", "a native-target value type declares no scalar")
                        .into());
                }
                for member in ["fields", "operations", "relationships", "supertypes"] {
                    if !ctx.array_field(member)?.is_empty() {
                        return Err(ctx
                            .malformed_in(member, "a clock value type declares no such members")
                            .into());
                    }
                }
                let target = ValueTypeRef::Clock;
                let bounds =
                    read_value_bounds(package, &ctx, at, node, Some((&key, &target)), &|_| false)?;
                records.push(DomainPackageRecord::AliasType(AliasTypeRecord {
                    key,
                    target,
                }));
                records.extend(bounds);
                return Ok(records);
            }
            // A bound on native `Clock`, a unit or an alias of either is not the
            // scalar's own constraint: it is read as carried, and the scalar is
            // read without it.
            let carried_here = |constraint: &Value| {
                constraint
                    .get("appliesTo")
                    .and_then(Value::as_str)
                    .is_some_and(|applies| {
                        applies == "ix://filament/native/Clock"
                            || applies.starts_with("ix://filament/unit/")
                            || names_bounded_alias(raw_types, type_positions, applies)
                    })
            };
            let mut own = std::borrow::Cow::Borrowed(type_value);
            if ctx.array_field("constraints")?.iter().any(carried_here) {
                records.extend(carried()?);
                if let Some(constraints) = own
                    .to_mut()
                    .get_mut("constraints")
                    .and_then(Value::as_array_mut)
                {
                    constraints.retain(|constraint| !carried_here(constraint));
                }
            }
            records.push(DomainPackageRecord::ScalarType(read_value_type(
                package, &own, node, at,
            )?));
        }
        meaning::SYSTEMS_PART => {
            records.push(DomainPackageRecord::Component(read_component(
                package, &ctx, node,
            )?));
        }
        meaning::SYSTEMS_PORT => {
            records.push(DomainPackageRecord::Endpoint(read_endpoint(
                package, &ctx, node,
            )?));
        }
        meaning::SYSTEMS_CONNECTION => {
            records.push(DomainPackageRecord::Relationship(read_connection(
                package, &ctx, node,
            )?));
        }
        meaning::SYSTEMS_ALLOCATION => {
            records.push(DomainPackageRecord::Allocation(read_allocation(
                package, &ctx, node,
            )?));
        }
        // A population is read from `populations[]`; a `types[]` entry
        // bound to it is a node not valid for its construct's meaning
        // (FR-056 "Meaning binding", FR-154's construct validity rule).
        meaning::POPULATION => {
            return Err(ctx
                .malformed_in(
                    "kind",
                    "a type definition is not valid for the population meaning",
                )
                .into());
        }
        other => {
            return Err(ctx
                .malformed_member(
                    MemberPath::new(MemberRoot::Constructs).name("meaning"),
                    format!("kind: resolves to {other:?}, outside FR-208 at constructs[].meaning"),
                )
                .into());
        }
    }
    if construct_meaning.as_str() != meaning::VALUE_TYPE {
        records.extend(carried()?);
    }
    Ok(records)
}

/// Uses FCD's option spelling accessors while the real document reader still
/// has the original Semantic IR member. The resulting `FieldMemberRecord`
/// keeps `typeRef` and `presence` independently; this check confirms that the
/// IR projection and the source members name the same Option<T> spelling.
fn validate_semantic_option_members(
    document: &SemanticReadIndex,
    type_value: &Value,
    at: &str,
) -> Result<(), ModelRefusal> {
    let validate = |member: &Value, member_at: String| -> Result<(), ModelRefusal> {
        let identity = member.get("identity").and_then(Value::as_str);
        let Some(identity) = identity else {
            return Ok(());
        };
        let Some(option) = document.member_options.get(identity) else {
            return Ok(());
        };
        let type_ref = member.get("typeRef").and_then(Value::as_str);
        let same_option = match option.spelling {
            agent_ix_semantic_ir::rules::OptionSpelling::Type => {
                type_ref.and_then(|type_ref| document.option_inner(type_ref))
                    == Some(option.inner.as_str())
            }
            agent_ix_semantic_ir::rules::OptionSpelling::Presence => {
                type_ref == Some(option.inner.as_str())
            }
        };
        if same_option {
            Ok(())
        } else {
            Err(NodeCtx::new(member, member_at).malformed_in(
                "typeRef",
                "the semantic-IR option spelling disagrees with the member typeRef",
            ))
        }
    };

    if let Some(fields) = type_value.get("fields").and_then(Value::as_array) {
        for (position, field) in fields.iter().enumerate() {
            validate(field, format!("{at}.fields[{position}]"))?;
        }
    }
    if let Some(operations) = type_value.get("operations").and_then(Value::as_array) {
        for (operation_position, operation) in operations.iter().enumerate() {
            if let Some(parameters) = operation.get("params").and_then(Value::as_array) {
                for (parameter_position, parameter) in parameters.iter().enumerate() {
                    validate(
                        parameter,
                        format!(
                            "{at}.operations[{operation_position}].params[{parameter_position}]"
                        ),
                    )?;
                }
            }
        }
    }
    Ok(())
}

/// What a domain package record names, for FR-103's frame-entry
/// classification.
#[derive(Clone, Copy, Eq, PartialEq)]
enum FrameEntryKind {
    Field,
    ObjectType,
    Process,
    Relationship,
    /// Every other record kind: a value type, a population, a component, an
    /// endpoint, an allocation or an operation.
    Other,
}

fn frame_entry_kind(record: &DomainPackageRecord) -> FrameEntryKind {
    match record {
        DomainPackageRecord::FieldMember(_) => FrameEntryKind::Field,
        DomainPackageRecord::ObjectType(_) => FrameEntryKind::ObjectType,
        DomainPackageRecord::Process(_) => FrameEntryKind::Process,
        // A relationship read from an object type's `relationships` array is
        // a navigation relationship, the only kind a frame can grant
        // (FR-103); a systems connection has no such slot.
        DomainPackageRecord::Relationship(relationship) if relationship.declared_at.is_some() => {
            FrameEntryKind::Relationship
        }
        DomainPackageRecord::Relationship(_) => FrameEntryKind::Other,
        DomainPackageRecord::Enum(_)
        | DomainPackageRecord::Variant(_)
        | DomainPackageRecord::RecordValueType(_)
        | DomainPackageRecord::TupleValueType(_)
        | DomainPackageRecord::TuplePosition(_)
        | DomainPackageRecord::EventType(_)
        | DomainPackageRecord::StateMachine(_)
        | DomainPackageRecord::Clause(_)
        | DomainPackageRecord::Namespace(_)
        | DomainPackageRecord::ScalarType(_)
        | DomainPackageRecord::SequenceType(_)
        | DomainPackageRecord::OptionType(_)
        | DomainPackageRecord::MapType(_)
        | DomainPackageRecord::AliasType(_)
        | DomainPackageRecord::ValueBound(_)
        | DomainPackageRecord::OperationMember(_)
        | DomainPackageRecord::Component(_)
        | DomainPackageRecord::Endpoint(_)
        | DomainPackageRecord::Allocation(_)
        | DomainPackageRecord::Population(_)
        | DomainPackageRecord::PersistenceInterface(_) => FrameEntryKind::Other,
    }
}

/// One `modifies`/`creates`/`deletes` array's entries, resolved against
/// `classification` in document order, checking the entries of `modifies`,
/// then `creates`, then `deletes` (FR-103's own document order), and
/// reporting the first that fails within this array. `expected` lists the
/// [`FrameEntryKind`] values this array admits (`Field` for `modifies`,
/// `ObjectType` or `Process` for `creates`/`deletes`).
fn resolve_frame_array(
    package: &str,
    classification: &HashMap<&str, FrameEntryKind>,
    frame: &PendingFrame,
    entries: &[(String, String)],
    expected: &[FrameEntryKind],
) -> Result<Vec<DeclarationKey>, ModelRefusal> {
    let mut keys = Vec::with_capacity(entries.len());
    for (entry, at) in entries {
        match classification.get(entry.as_str()) {
            None => {
                return Err(missing_frame_declaration(
                    frame.node.clone(),
                    frame.artifact.clone(),
                    frame.span,
                    entry,
                    at,
                ));
            }
            Some(kind) if expected.contains(kind) => {
                let key = declaration_key(package, entry);
                if !keys.contains(&key) {
                    keys.push(key);
                }
            }
            Some(_) => {
                return Err(malformed_frame_entry(
                    frame.node.clone(),
                    frame.artifact.clone(),
                    frame.span,
                    entry,
                    at,
                ));
            }
        }
    }
    Ok(keys)
}

/// The package-wide facts a [`PendingFrame`] resolves against.
struct FrameIndex<'a> {
    /// What each record names, by node identity.
    classification: HashMap<&'a str, FrameEntryKind>,
    /// Each field's owning object type, by the field's key.
    field_owners: HashMap<&'a DeclarationKey, &'a DeclarationKey>,
    /// Each object type's declared supertypes, by the type's key.
    supertypes: HashMap<&'a DeclarationKey, &'a [DeclarationKey]>,
}

impl<'a> FrameIndex<'a> {
    fn of(records: &'a [DomainPackageRecord]) -> Self {
        let mut index = Self {
            classification: HashMap::with_capacity(records.len()),
            field_owners: HashMap::new(),
            supertypes: HashMap::new(),
        };
        for record in records {
            index
                .classification
                .insert(record.key().node.as_str(), frame_entry_kind(record));
            match record {
                DomainPackageRecord::FieldMember(field) => {
                    index.field_owners.insert(&field.key, &field.owner);
                }
                DomainPackageRecord::ObjectType(object) => {
                    index
                        .supertypes
                        .insert(&object.key, object.supertypes.as_slice());
                }
                _ => {}
            }
        }
        index
    }

    /// Whether object type `declaring` is `ancestor` or inherits from it,
    /// through the declared `supertypes` (each type visited once).
    fn conforms(&self, declaring: &DeclarationKey, ancestor: &DeclarationKey) -> bool {
        let mut visited: Vec<&DeclarationKey> = Vec::new();
        let mut pending: Vec<&DeclarationKey> = vec![declaring];
        while let Some(key) = pending.pop() {
            if key == ancestor {
                return true;
            }
            if visited.contains(&key) {
                continue;
            }
            visited.push(key);
            if let Some(supertypes) = self.supertypes.get(key) {
                pending.extend(supertypes.iter());
            }
        }
        false
    }
}

/// FR-154: a `modifies_receiver` array's entries, in document order. An
/// entry names a field among the own and inherited fields of the
/// operation's declaring object type; an entry naming no declaration
/// refuses `missing-name`, and one of any other meaning, or a field of a
/// type the declaring type does not conform to, refuses
/// `malformed-declaration`.
fn resolve_receiver_modifies(
    package: &str,
    index: &FrameIndex<'_>,
    frame: &PendingFrame,
) -> Result<Vec<DeclarationKey>, ModelRefusal> {
    let mut keys: Vec<DeclarationKey> = Vec::with_capacity(frame.modifies_receiver.len());
    for (entry, at) in &frame.modifies_receiver {
        let granted = match index.classification.get(entry.as_str()) {
            None => {
                return Err(missing_frame_declaration(
                    frame.node.clone(),
                    frame.artifact.clone(),
                    frame.span,
                    entry,
                    at,
                ));
            }
            Some(FrameEntryKind::Field) => index
                .field_owners
                .get(&declaration_key(package, entry))
                .zip(frame.receiver_type.as_ref())
                .is_some_and(|(owner, declaring)| index.conforms(declaring, owner)),
            Some(_) => false,
        };
        if !granted {
            return Err(malformed_frame_entry(
                frame.node.clone(),
                frame.artifact.clone(),
                frame.span,
                entry,
                at,
            ));
        }
        let key = declaration_key(package, entry);
        if !keys.contains(&key) {
            keys.push(key);
        }
    }
    Ok(keys)
}

/// FR-154: a `deletes_parameters` array's entries, in document order. Each
/// names a parameter of the operation typed `Reference<T>` for an object
/// type `T`; any other name refuses `missing-name`.
fn resolve_deletes_parameters(
    index: &FrameIndex<'_>,
    frame: &PendingFrame,
) -> Result<Vec<String>, ModelRefusal> {
    let mut names: Vec<String> = Vec::with_capacity(frame.deletes_parameters.len());
    for (name, at) in &frame.deletes_parameters {
        let is_reference = frame
            .parameters
            .iter()
            .find(|(parameter, _)| parameter == name)
            .is_some_and(|(_, value_type)| {
                value_type.as_package().is_some_and(|object| {
                    index.classification.get(object.node.as_str())
                        == Some(&FrameEntryKind::ObjectType)
                })
            });
        if !is_reference {
            return Err(missing_frame_declaration(
                frame.node.clone(),
                frame.artifact.clone(),
                frame.span,
                name,
                at,
            ));
        }
        if !names.contains(name) {
            names.push(name.clone());
        }
    }
    Ok(names)
}

/// One [`PendingFrame`]'s resolved [`OperationEffect`]: the member shapes
/// were read already; the entries are checked in this order, `modifies`,
/// `modifies_receiver`, `creates`, `deletes`, `deletes_parameters`, each in
/// document order, reporting the first that fails (FR-154 "Intake"). Once
/// every entry resolves, a `modifies` entry and a `modifies_receiver` entry
/// for one field refuse `conflicting-binding` at the later entry.
fn resolve_frame(
    package: &str,
    index: &FrameIndex<'_>,
    frame: &PendingFrame,
) -> Result<OperationEffect, ModelRefusal> {
    let classification = &index.classification;
    let modifies = resolve_frame_array(
        package,
        classification,
        frame,
        &frame.modifies,
        &[FrameEntryKind::Field, FrameEntryKind::Relationship],
    )?;
    let receiver_modifies = resolve_receiver_modifies(package, index, frame)?;
    let creates = resolve_frame_array(
        package,
        classification,
        frame,
        &frame.creates,
        &[FrameEntryKind::ObjectType, FrameEntryKind::Process],
    )?;
    let deletes = resolve_frame_array(
        package,
        classification,
        frame,
        &frame.deletes,
        &[FrameEntryKind::ObjectType, FrameEntryKind::Process],
    )?;
    let deletes_arguments = resolve_deletes_parameters(index, frame)?;
    for (entry, at) in &frame.modifies_receiver {
        if let Some((_, every_object_at)) = frame
            .modifies
            .iter()
            .find(|(candidate, _)| candidate == entry)
        {
            return Err(ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::ConflictingBinding {
                    key: frame.operation.clone(),
                    member: Some(MemberPath::from_document_location(at)),
                },
                detail: format!(
                    "{at}: {entry:?} is scoped to the receiver here and to every object at                      {every_object_at} of operation {}",
                    frame.node
                ),
            });
        }
    }
    Ok(OperationEffect {
        modifies,
        creates,
        deletes,
        receiver_modifies,
        deletes_receiver: frame.deletes_receiver,
        deletes_arguments,
    })
}

/// FR-103: resolves every [`PendingFrame`] `read_operation_member` queued,
/// against a package-wide classification of every record `read_nodes`
/// collected (order-independent: TC-458-AC-5), and writes each resolved
/// [`OperationEffect`] onto its own [`OperationMemberRecord`] in `records`.
/// Every resolution failure is collected into `refusals`, exactly as every
/// other node's own refusal is (FR-154, `model-complete.md`:74-83).
fn resolve_pending_frames(
    package: &str,
    pending: &[PendingFrame],
    records: &mut [DomainPackageRecord],
    refusals: &mut Vec<ModelRefusal>,
) {
    let index = FrameIndex::of(records);
    let mut resolved: Vec<(DeclarationKey, OperationEffect)> = Vec::with_capacity(pending.len());
    for frame in pending {
        match resolve_frame(package, &index, frame) {
            Ok(effect) => resolved.push((frame.operation.clone(), effect)),
            Err(refusal) => refusals.push(refusal),
        }
    }
    if !refusals.is_empty() {
        return;
    }
    for (operation, effect) in resolved {
        let member = records.iter_mut().find(|record| record.key() == &operation);
        // `operation` is always a key `read_operation_member` minted for the
        // very `OperationMemberRecord` its own caller (`read_object_type`)
        // pushed into `records` moments before queuing this `PendingFrame`
        // (see `PendingFrame`'s own doc comment) -- a miss here is a broken
        // invariant of this reader, never a property of the package, so it
        // is loud in every debug build (every test in this crate runs
        // unoptimized) rather than a silent no-op that would admit the
        // operation with the empty effect in release.
        debug_assert!(
            matches!(member, Some(DomainPackageRecord::OperationMember(_))),
            "resolve_pending_frames: {operation:?} names no OperationMemberRecord of records"
        );
        if let Some(DomainPackageRecord::OperationMember(member)) = member {
            member.effect = effect;
        }
    }
}

/// One document node under the combined `types[]`/`populations[]` ascending
/// sort ("ascending by declaration key", `model-complete.md`:74). Carries
/// its own array position (rather than re-deriving it by searching `types`/
/// `populations` back for a pointer match) so the read loop below reports
/// against the same `$.types[N]`/`$.populations[N]` path this node was
/// built from.
enum DocumentNode<'a> {
    Type(&'a Value, usize, String),
    Population(&'a Value, usize, String),
}

/// Reads an admitted Semantic IR 2.0.0 document's `types[]` and
/// `populations[]` into [`DomainPackageRecord`]s under `package_identity`.
/// Reads every node -- ascending by its own declaration key -- and collects
/// every refusal rather than stopping at the first (FR-154,
/// `model-complete.md`:74-83): `Ok` only when every node read cleanly,
/// `Err` with every node's refusal, in that same ascending order, otherwise.
#[implements("FR-056-AC-2")]
pub fn read_records(
    package_identity: &str,
    document: &PackageDocument,
) -> Result<Vec<DomainPackageRecord>, Vec<ModelRefusal>> {
    validate_with_semantic_ir(document)?;
    let semantic = document.semantic.as_ref().ok_or_else(|| {
        vec![NodeCtx::new(&document.tree, "$").malformed_in(
            "types",
            "accepted semantic-IR document has no readable type array",
        )]
    })?;
    read_nodes_with_semantic(package_identity, &document.tree, Some(semantic))
}

/// Read an admitted document with every declaration's original construct
/// meaning and FCD origin. No origin is inferred from a key or another
/// declaration, and no metadata enters a normalization preimage. Typed
/// declaration refusals are retained on the package until normalization has
/// charged all source records, as FR-154 requires. A shared reader refusal
/// ends intake before those declaration checks, retaining the reader's order.
#[ix_trace_rs::string_edge]
#[implements("FR-056-AC-2")]
pub fn read_domain_package(
    selection: DomainPackageRef,
    document: &PackageDocument,
) -> Result<DomainPackage, Vec<ModelRefusal>> {
    validate_with_semantic_ir(document)?;
    let mut intake_refusals = Vec::new();
    let semantic = document.semantic.as_ref();
    let (records, reader_refusals) =
        read_nodes_partial(&selection.identity, &document.tree, semantic, true);
    let mut reported = std::collections::BTreeSet::new();
    for refusal in reader_refusals {
        // A node read once per path that reaches it (an alias chain over a
        // Decimal reaches it again) repeats one refusal.
        if let Some(node) = refusal_node(&refusal) {
            if !reported.insert((node.to_owned(), refusal.detail.clone())) {
                continue;
            }
        }
        intake_refusals.push(refusal);
    }
    intake_refusals.sort_by(|left, right| refusal_node(left).cmp(&refusal_node(right)));
    let refused_nodes: std::collections::BTreeSet<String> = intake_refusals
        .iter()
        .filter_map(refusal_node)
        .map(str::to_owned)
        .collect();
    let (meanings, read_meanings) = match meaning_index(&document.tree) {
        Ok(meanings) => (meanings, true),
        Err(refusal) if intake_refusals.is_empty() => {
            intake_refusals.push(refusal);
            (HashMap::new(), false)
        }
        Err(_) => (HashMap::new(), false),
    };
    let mut originals = BTreeMap::new();
    let declared: std::collections::BTreeSet<_> = records
        .iter()
        .map(DomainPackageRecord::key)
        .cloned()
        .collect();
    if read_meanings {
        for array in ["types", "populations"] {
            for (position, node) in document
                .tree
                .get(array)
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .enumerate()
            {
                // A refused node still keeps its origin: the refusals normalization
                // adds for it (FR-154) read it. Only the origin's own defects are
                // not reported twice.
                let node_refused = node
                    .get("identity")
                    .and_then(Value::as_str)
                    .is_some_and(|identity| refused_nodes.contains(identity));
                let at = format!("$.{array}[{position}]");
                let ctx = NodeCtx::new(node, &at);
                let result = (|| {
                    let identity = ctx.str_field("identity")?;
                    let meaning = match node.get("kind") {
                        Some(kind) if kind.is_object() => {
                            let kind = ctx.kind_key()?;
                            Some(
                                meanings
                                    .get(&(kind.0.to_owned(), kind.1.to_owned()))
                                    .ok_or_else(|| {
                                        ctx.malformed_in("kind", "names no constructs[] entry")
                                    })?
                                    .clone(),
                            )
                        }
                        Some(kind)
                            if matches!(
                                kind.as_str(),
                                Some("option" | "sequence" | "map" | "reference")
                            ) =>
                        {
                            None
                        }
                        Some(kind) if kind.as_str() == Some("alias") => {
                            // The FCD core aliases (the native Timestamp, a
                            // clock, a unit) have a reader admission but no
                            // FR-208 construct meaning. `read_type_node`
                            // validates their shapes.
                            None
                        }
                        _ => {
                            return Err(ctx.malformed_in(
                                "kind",
                                "a bare-string core kind is not a declared FR-208 meaning",
                            ));
                        }
                    };
                    let origin = node
                        .get("origin")
                        .ok_or_else(|| ctx.malformed_in("origin", "missing"))?;
                    originals.insert(
                        declaration_key(&selection.identity, identity),
                        OriginalDeclaration {
                            meaning,
                            origin: origin.clone(),
                            member_name: None,
                        },
                    );
                    for (case_position, case) in node
                        .get("variants")
                        .and_then(Value::as_array)
                        .into_iter()
                        .flatten()
                        .enumerate()
                    {
                        let case_ctx =
                            NodeCtx::new(case, format!("{at}.variants[{case_position}]"));
                        let case_key =
                            declaration_key(&selection.identity, case_ctx.str_field("identity")?);
                        if !declared.contains(&case_key) {
                            continue;
                        }
                        let origin = case
                            .get("origin")
                            .ok_or_else(|| case_ctx.malformed("origin: missing"))?;
                        originals.insert(
                            case_key,
                            OriginalDeclaration {
                                meaning: None,
                                origin: origin.clone(),
                                member_name: Some(case_ctx.str_field("name")?.to_owned()),
                            },
                        );
                    }
                    for members in ["fields", "operations", "relationships", "clauses"] {
                        for (member_position, member) in node
                            .get(members)
                            .and_then(Value::as_array)
                            .into_iter()
                            .flatten()
                            .enumerate()
                        {
                            let member_at = format!("{at}.{members}[{member_position}]");
                            let member_ctx = NodeCtx::new(member, &member_at);
                            let member_identity = member_ctx.str_field("identity")?;
                            let member_key = declaration_key(&selection.identity, member_identity);
                            if !declared.contains(&member_key) {
                                continue;
                            }
                            let name = member
                                .get("sourceEnd")
                                .and_then(|end| end.get("role"))
                                .and_then(Value::as_str)
                                .or_else(|| member_identity_name(identity, member_identity))
                                .ok_or_else(|| {
                                    member_ctx
                                        .malformed_in("identity", "has no declared member name")
                                })?;
                            let origin = member
                                .get("origin")
                                .ok_or_else(|| member_ctx.malformed_in("origin", "missing"))?;
                            originals.insert(
                                member_key,
                                OriginalDeclaration {
                                    meaning: None,
                                    origin: origin.clone(),
                                    member_name: Some(name.to_owned()),
                                },
                            );
                            if members == "operations" {
                                for (position, parameter) in member
                                    .get("params")
                                    .and_then(Value::as_array)
                                    .into_iter()
                                    .flatten()
                                    .enumerate()
                                {
                                    let parameter_ctx = NodeCtx::new(
                                        parameter,
                                        format!("{member_at}.params[{position}]"),
                                    );
                                    if let Some(origin) = parameter.get("origin") {
                                        originals.insert(
                                            declaration_key(
                                                &selection.identity,
                                                parameter_ctx.str_field("identity")?,
                                            ),
                                            OriginalDeclaration {
                                                meaning: None,
                                                origin: origin.clone(),
                                                member_name: Some(
                                                    parameter_ctx.str_field("name")?.to_owned(),
                                                ),
                                            },
                                        );
                                    }
                                }
                            }
                        }
                    }
                    Ok::<_, ModelRefusal>(())
                })();
                if let Err(refusal) = result {
                    if !node_refused
                        && !refusal_node(&refusal).is_some_and(|node| refused_nodes.contains(node))
                    {
                        intake_refusals.push(refusal);
                    }
                }
            }
        }
    }
    intake_refusals.sort_by(|left, right| refusal_node(left).cmp(&refusal_node(right)));
    // FCD validates these graph declarations at I1. Keep their authored
    // identities and exact coefficients so S3 can resolve an owner-qualified
    // time unit without inventing an unqualified source unit.
    let dimensions = document
        .tree
        .get("dimensions")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|node| {
            let identity = node.get("identity")?.as_str()?;
            let name = node.get("name")?.as_str()?;
            let written = node.get("terms")?.as_array()?;
            let terms = written
                .iter()
                .map(|term| {
                    let dimension = term.get("dimension")?.as_str()?;
                    let exponent = term.get("exponent")?.as_str()?;
                    Some((
                        declaration_key(&selection.identity, dimension),
                        <filament_exact::Integer as std::str::FromStr>::from_str(exponent).ok()?,
                    ))
                })
                .collect::<Option<Vec<_>>>()?;
            Some(PackageDimensionRecord {
                key: declaration_key(&selection.identity, identity),
                name: name.to_owned(),
                base: written.is_empty(),
                terms,
            })
        })
        .collect();
    let units = document
        .tree
        .get("units")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|node| {
            let identity = node.get("identity")?.as_str()?;
            let name = node.get("name")?.as_str()?;
            let dimension = node.get("dimension")?.as_str()?;
            let scale = node.get("scale")?.as_str()?;
            let offset = node.get("offset")?.as_str()?;
            let target = node.get("target").and_then(Value::as_str);
            Some(PackageUnitRecord {
                key: declaration_key(&selection.identity, identity),
                name: name.to_owned(),
                dimension: declaration_key(&selection.identity, dimension),
                target: target.map(|target| declaration_key(&selection.identity, target)),
                scale: scale.to_owned(),
                offset: offset.to_owned(),
            })
        })
        .collect();
    Ok(DomainPackage {
        model_selection: selection,
        records,
        dimensions,
        units,
        foreign: std::collections::BTreeSet::new(),
        originals,
        intake_refusals,
        declared_record_count: Some(source_record_count(&document.tree)),
    })
}

pub(crate) fn refusal_node(refusal: &ModelRefusal) -> Option<&str> {
    match &refusal.cause {
        ModelRefusalCause::IntakeMalformedDeclaration { node, .. }
        | ModelRefusalCause::UnpreservedModelMeaning { node, .. }
        | ModelRefusalCause::IntakeMissingDeclaration { node, .. }
        | ModelRefusalCause::UnsupportedDeclarationForm { node, .. } => Some(node),
        ModelRefusalCause::ConflictingBinding { key, .. }
        | ModelRefusalCause::AmbiguousName { key, .. } => Some(&key.node),
        _ => None,
    }
}

/// The declaration records FR-506 normalization charges, including source
/// records that a partial typed read may omit after an earlier refusal.
#[implements("FR-506-AC-1")]
fn source_record_count(document: &Value) -> usize {
    let types = document.get("types").and_then(Value::as_array);
    let populations = document.get("populations").and_then(Value::as_array);
    let mut count = types.map_or(0, Vec::len) + populations.map_or(0, Vec::len);
    for type_value in types.into_iter().flatten() {
        for member in ["fields", "operations", "relationships", "clauses"] {
            count += type_value
                .get(member)
                .and_then(Value::as_array)
                .map_or(0, Vec::len);
        }
    }
    count
}

/// [`read_records`]'s per-node reader over a document
/// [`validate_with_semantic_ir`] has already accepted. Every shape the
/// validator guarantees is still checked, so a dependency pin that stops
/// guaranteeing one degrades to a refusal rather than a panic.
#[cfg(all(test, feature = "test-heavy"))]
fn read_nodes(
    package_identity: &str,
    document: &Value,
) -> Result<Vec<DomainPackageRecord>, Vec<ModelRefusal>> {
    read_nodes_with_semantic(package_identity, document, None)
}

fn read_nodes_with_semantic(
    package_identity: &str,
    document: &Value,
    semantic: Option<&SemanticReadIndex>,
) -> Result<Vec<DomainPackageRecord>, Vec<ModelRefusal>> {
    let (records, refusals) = read_nodes_partial(package_identity, document, semantic, true);
    if refusals.is_empty() {
        Ok(records)
    } else {
        Err(refusals)
    }
}

fn read_nodes_partial(
    package_identity: &str,
    document: &Value,
    semantic: Option<&SemanticReadIndex>,
    resolve_frames: bool,
) -> (Vec<DomainPackageRecord>, Vec<ModelRefusal>) {
    let meanings = match meaning_index(document) {
        Ok(meanings) => meanings,
        Err(refusal) => return (Vec::new(), vec![refusal]),
    };
    let shapes = shape_index(document);
    // `agent-ix-semantic-ir`'s own `IR_MEMBERS` requires `types` present and
    // `expect_array` guarantees it is an array; `populations` is optional
    // but array-shaped when present.
    let root = NodeCtx::new(document, "$");
    let Some(types) = document.get("types").and_then(Value::as_array) else {
        return (
            Vec::new(),
            vec![root.malformed_in("types", "missing or not an array")],
        );
    };
    let populations = match root.array_field("populations") {
        Ok(populations) => populations,
        Err(refusal) => return (Vec::new(), vec![refusal]),
    };

    // Each type identity -> the meaning its `kind` resolves to, for the
    // cross-node meaning checks (a record value type's supertypes).
    let type_meanings: HashMap<&str, &str> = types
        .iter()
        .filter_map(|type_value| {
            let identity = type_value.get("identity")?.as_str()?;
            let kind = type_value.get("kind")?;
            let key = (
                kind.get("module")?.as_str()?.to_owned(),
                kind.get("name")?.as_str()?.to_owned(),
            );
            Some((identity, meanings.get(&key)?.as_str()))
        })
        .collect();
    let mut rational_types: std::collections::BTreeSet<String> = types
        .iter()
        .filter(|type_value| type_value.get("scalar").and_then(Value::as_str) == Some("rational"))
        .filter_map(|type_value| type_value.get("identity")?.as_str().map(str::to_owned))
        .collect();
    loop {
        let newly_resolved: Vec<String> = types
            .iter()
            .filter_map(|type_value| {
                let target = type_value.get("target")?.as_str()?;
                if rational_types.contains(target) {
                    type_value.get("identity")?.as_str().map(str::to_owned)
                } else {
                    None
                }
            })
            .filter(|identity| !rational_types.contains(identity))
            .collect();
        if newly_resolved.is_empty() {
            break;
        }
        rational_types.extend(newly_resolved);
    }
    let mut unbounded_rationals: std::collections::BTreeSet<String> = types
        .iter()
        .filter(|type_value| type_value.get("scalar").and_then(Value::as_str) == Some("rational"))
        .filter(|type_value| {
            type_value
                .get("constraints")
                .and_then(Value::as_array)
                .is_none_or(Vec::is_empty)
        })
        .filter_map(|type_value| type_value.get("identity")?.as_str().map(str::to_owned))
        .collect();
    loop {
        let reached: Vec<String> = types
            .iter()
            .filter(|type_value| {
                type_value
                    .get("target")
                    .and_then(Value::as_str)
                    .is_some_and(|target| unbounded_rationals.contains(target))
            })
            .filter_map(|type_value| type_value.get("identity")?.as_str().map(str::to_owned))
            .filter(|identity| !unbounded_rationals.contains(identity))
            .collect();
        if reached.is_empty() {
            break;
        }
        unbounded_rationals.extend(reached);
    }
    let mut nodes: Vec<DocumentNode<'_>> = Vec::with_capacity(types.len() + populations.len());
    for (position, type_value) in types.iter().enumerate() {
        let at = format!("$.types[{position}]");
        let label = node_identity_label(type_value, &at);
        nodes.push(DocumentNode::Type(type_value, position, label));
    }
    for (position, population) in populations.iter().enumerate() {
        let at = format!("$.populations[{position}]");
        let label = node_identity_label(population, &at);
        nodes.push(DocumentNode::Population(population, position, label));
    }
    nodes.sort_by(|a, b| {
        let label = |node: &DocumentNode<'_>| match node {
            DocumentNode::Type(_, _, label) | DocumentNode::Population(_, _, label) => {
                label.clone()
            }
        };
        label(a).cmp(&label(b))
    });

    let mut records = Vec::new();
    let mut refusals = Vec::new();
    let mut pending: Vec<PendingFrame> = Vec::new();
    let mut namespace_members: HashMap<DeclarationKey, DeclarationKey> = HashMap::new();
    let type_positions: HashMap<String, usize> = types
        .iter()
        .enumerate()
        .filter_map(|(position, type_value)| {
            Some((type_value.get("identity")?.as_str()?.to_owned(), position))
        })
        .collect();
    let type_reader = TypeNodeReader {
        package: package_identity,
        raw_types: types,
        type_positions,
        decimal_type_cache: std::cell::RefCell::new(HashMap::new()),
        meanings: &meanings,
        shapes: &shapes,
        type_meanings: &type_meanings,
        rational_types: &rational_types,
        unbounded_rationals: &unbounded_rationals,
        semantic,
    };
    for node in nodes {
        match node {
            DocumentNode::Type(type_value, position, _) => {
                let at = format!("$.types[{position}]");
                match read_type_node(&type_reader, type_value, &at, &mut pending) {
                    Ok(mut new_records) => {
                        let mut duplicate = None;
                        for record in &new_records {
                            if let DomainPackageRecord::Namespace(namespace) = record {
                                for (position, member) in namespace.members.iter().enumerate() {
                                    if namespace_members.contains_key(member) {
                                        duplicate = Some(
                                            NodeCtx::new(
                                                type_value,
                                                format!("{at}.members[{position}]"),
                                            )
                                            .malformed(
                                                "member: already belongs to an earlier namespace",
                                            ),
                                        );
                                        break;
                                    }
                                }
                                if duplicate.is_none() {
                                    for member in &namespace.members {
                                        namespace_members
                                            .insert(member.clone(), namespace.key.clone());
                                    }
                                }
                            }
                        }
                        if let Some(refusal) = duplicate {
                            refusals.push(refusal);
                        } else {
                            records.append(&mut new_records);
                        }
                    }
                    Err(found) => refusals.extend(found),
                }
            }
            DocumentNode::Population(population, position, _) => {
                let at = format!("$.populations[{position}]");
                let ctx = NodeCtx::new(population, at.clone());
                let result = read_type_identity(package_identity, &ctx).and_then(|(_, key)| {
                    read_population(package_identity, &ctx, &key.node, &meanings)
                });
                match result {
                    Ok(record) => records.push(DomainPackageRecord::Population(record)),
                    Err(refusal) => refusals.push(refusal),
                }
            }
        }
    }
    inherit_process_identity_fields(&mut records);
    check_rational_member_constraints(types, &rational_types, document, &mut refusals);
    prefer_key_refusals(package_identity, types, &records, &mut refusals);
    if refusals.is_empty() {
        check_alias_chains(types, &mut records, &mut refusals);
        resolve_clock_reference_types(types, &mut records, &mut refusals);
        check_map_types(types, &records, &mut refusals);
    }
    // FR-103: resolve every queued operation frame against the whole
    // package's own records, only once every node above has been read --
    // an entry may name a sibling type's field or a type declared later in
    // the document (TC-458-AC-5: admission is deterministic regardless of
    // document order). Skipped entirely when an earlier node already
    // refused: a broken package resolves no frame.
    if refusals.is_empty() && resolve_frames {
        resolve_pending_frames(package_identity, &pending, &mut records, &mut refusals);
    }
    (records, refusals)
}

/// Resolve canonical reference definitions through the same alias records as
/// clock places, then retain their declaration identity with a data leaf.
fn resolve_clock_reference_types(
    types: &[Value],
    records: &mut [DomainPackageRecord],
    refusals: &mut Vec<ModelRefusal>,
) {
    let snapshot = records.to_vec();
    for record in records {
        let DomainPackageRecord::AliasType(alias) = record else {
            continue;
        };
        let Some((position, definition)) = types.iter().enumerate().find(|(_, definition)| {
            definition.get("identity").and_then(Value::as_str) == Some(alias.key.node.as_str())
                && definition.get("kind").and_then(Value::as_str) == Some("reference")
        }) else {
            continue;
        };
        let resolved = super::domain_package::unaliased(&alias.target, |key| {
            snapshot.iter().find(|record| record.key() == key)
        });
        if matches!(resolved, Some((ValueTypeRef::Clock, 0))) {
            alias.target = ValueTypeRef::Resolved(Box::new(crate::check::clock_reference_type()));
        } else {
            refusals.push(
                NodeCtx::new(definition, format!("$.types[{position}]")).malformed_in(
                    "target",
                    "a clock reference target names Clock or an alias of Clock",
                ),
            );
        }
    }
}

/// What a map's key type resolves to (FSpec FR-154 "Map types").
enum KeyEligibility {
    /// A scalar key type.
    Scalar,
    /// A type that is no scalar key type: `ill_typed`/`operator-ineligible`.
    Ineligible,
    /// A node that is no type at all: `malformed-declaration`.
    NotAType,
}

/// Whether `keys` is a scalar key type, following an alias chain to its end
/// (FSpec FR-154 "Map types": a native `Boolean`, `Integer`, `Float32`,
/// `Float64`, `Text`, `String`, `UUID` or `Timestamp`, a unit, a scalar type
/// of the package other than a `Decimal`, a payload-free variant type, or an
/// alias reaching one of those). A key naming no record of the package draws
/// nothing here: its missing declaration is the validator's.
fn key_eligibility(records: &[DomainPackageRecord], keys: &ValueTypeRef) -> Option<KeyEligibility> {
    let mut keys = keys.clone();
    for _ in 0..=records.len() {
        let key = match &keys {
            ValueTypeRef::Clock => return Some(KeyEligibility::Ineligible),
            ValueTypeRef::Unit(_) => return Some(KeyEligibility::Scalar),
            ValueTypeRef::Resolved(_) => return Some(KeyEligibility::Ineligible),
            ValueTypeRef::Native(native) => {
                return Some(
                    if matches!(native, NativeValueType::Rational | NativeValueType::Decimal) {
                        KeyEligibility::Ineligible
                    } else {
                        KeyEligibility::Scalar
                    },
                );
            }
            ValueTypeRef::Package(key) => key,
        };
        match records.iter().find(|record| record.key() == key)? {
            DomainPackageRecord::AliasType(alias) => keys = alias.target.clone(),
            DomainPackageRecord::ScalarType(scalar) => {
                // FSpec FR-154 "Map types": a bounded `Rational[n1, n2; d1,
                // d2]` is a scalar key type; an unbounded Rational (no
                // domain), the native `Rational` and a `Decimal` are not (a
                // value type no FR-322 row binds).
                return Some(
                    if matches!(
                        scalar.domain,
                        ScalarValueDomain::Native(
                            NativeValueType::Decimal | NativeValueType::Rational
                        ) | ScalarValueDomain::Decimal(_)
                            | ScalarValueDomain::Rational { domain: None, .. }
                    ) {
                        KeyEligibility::Ineligible
                    } else {
                        KeyEligibility::Scalar
                    },
                );
            }
            DomainPackageRecord::Enum(_) => {
                let payload = records.iter().any(|record| {
                    matches!(record, DomainPackageRecord::Variant(case)
                        if &case.owner == key && case.payload_type.is_some())
                });
                return Some(if payload {
                    KeyEligibility::Ineligible
                } else {
                    KeyEligibility::Scalar
                });
            }
            DomainPackageRecord::ObjectType(_)
            | DomainPackageRecord::RecordValueType(_)
            | DomainPackageRecord::TupleValueType(_)
            | DomainPackageRecord::SequenceType(_)
            | DomainPackageRecord::OptionType(_)
            | DomainPackageRecord::MapType(_) => return Some(KeyEligibility::Ineligible),
            _ => return Some(KeyEligibility::NotAType),
        }
    }
    None
}

/// The refusal the key type `keys` of the map `map` (node `node`, at
/// `position` of `types`) draws, if any: `ill_typed`/`operator-ineligible`
/// for a key that is no scalar key type, `malformed-declaration` for one that
/// names a node that is no type.
fn map_key_refusal(
    records: &[DomainPackageRecord],
    node: &Value,
    position: usize,
    keys: &ValueTypeRef,
) -> Option<ModelRefusal> {
    let ctx = NodeCtx::new(node, format!("$.types[{position}]"));
    match key_eligibility(records, keys)? {
        KeyEligibility::Scalar => None,
        KeyEligibility::NotAType => {
            Some(ctx.malformed_in("keys", format!("{keys} names a node that is no type")))
        }
        KeyEligibility::Ineligible => {
            let identity = node.get("identity").and_then(Value::as_str).unwrap_or("");
            Some(ModelRefusal {
                code: Code::IllTyped,
                cause: ModelRefusalCause::OperatorIneligible,
                detail: format!("TypeDefinition.keys on {identity}: {keys} is no scalar key type"),
            })
        }
    }
}

/// The key type of every package map, once every node is read (FSpec FR-154
/// "Map types"): a key that is no scalar key type refuses
/// `ill_typed`/`operator-ineligible` at `TypeDefinition.keys`, and a key that
/// names a node that is no type refuses `malformed-declaration` there.
fn check_map_types(
    types: &[Value],
    records: &[DomainPackageRecord],
    refusals: &mut Vec<ModelRefusal>,
) {
    for record in records {
        let DomainPackageRecord::MapType(map) = record else {
            continue;
        };
        let Some((position, node)) = types.iter().enumerate().find(|(_, value)| {
            value.get("identity").and_then(Value::as_str) == Some(map.key.node.as_str())
        }) else {
            continue;
        };
        refusals.extend(map_key_refusal(records, node, position, &map.keys));
    }
}

/// A map refused for its `values` or its `bound` whose key is also no scalar
/// key type reports the key (FR-154 "Map types": `keys` eligibility is judged
/// before `values` and `bound`). Replaces that refusal with the key's.
fn prefer_key_refusals(
    package: &str,
    types: &[Value],
    records: &[DomainPackageRecord],
    refusals: &mut [ModelRefusal],
) {
    for refusal in refusals.iter_mut() {
        let (ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
        | ModelRefusalCause::UnpreservedModelMeaning { node, member, .. }) = &refusal.cause
        else {
            continue;
        };
        if *member != MemberPath::type_definition().name("values")
            && *member != MemberPath::type_definition().name("bound")
        {
            continue;
        }
        let Some((position, declared)) = types.iter().enumerate().find(|(_, value)| {
            value.get("identity").and_then(Value::as_str) == Some(node.as_str())
        }) else {
            continue;
        };
        if declared.get("kind").and_then(Value::as_str) != Some("map") {
            continue;
        }
        let Some(keys) = declared.get("keys").and_then(Value::as_str) else {
            continue;
        };
        let ctx = NodeCtx::new(declared, format!("$.types[{position}]"));
        let Ok(keys) = read_value_type_ref(package, &ctx, keys, true) else {
            continue;
        };
        if let Some(key_refusal) = map_key_refusal(records, declared, position, &keys) {
            *refusal = key_refusal;
        }
    }
}

/// The alias chains and value bounds of the package, once every node is read
/// (FSpec FR-154 "Unit bounds", FR-230 "Clock constraints on a type"): an
/// alias whose `target` names another alias of the package resolves through
/// it to `Clock` or a unit, and a bound on such an alias bounds what the
/// chain ends at; a `min` above a `max` on the same type, on any two nodes,
/// refuses at the later constraint, in reading order.
///
/// Each refusal is `malformed-declaration`: at `TypeDefinition.target` for
/// an alias whose chain ends at no clock, unit, or Option<T> value type, or returns to an alias it
/// passed; at `Constraint.operands` for a negative clock bound and for the
/// later of a crossed pair.
fn check_alias_chains(
    types: &[Value],
    records: &mut [DomainPackageRecord],
    refusals: &mut Vec<ModelRefusal>,
) {
    let resolved = |records: &[DomainPackageRecord], target: &ValueTypeRef| {
        let mut target = target.clone();
        for _ in 0..=records.len() {
            let ValueTypeRef::Package(key) = &target else {
                return matches!(target, ValueTypeRef::Clock | ValueTypeRef::Unit(_))
                    .then_some(target);
            };
            target = records.iter().find_map(|record| match record {
                DomainPackageRecord::AliasType(alias) if &alias.key == key => {
                    Some(alias.target.clone())
                }
                _ => None,
            })?;
        }
        None
    };
    let alias_target_resolves = |records: &[DomainPackageRecord], target: &ValueTypeRef| {
        let mut target = target.clone();
        for _ in 0..=records.len() {
            let ValueTypeRef::Package(key) = &target else {
                return matches!(target, ValueTypeRef::Clock | ValueTypeRef::Unit(_));
            };
            match records.iter().find(|record| record.key() == key) {
                Some(DomainPackageRecord::AliasType(alias)) => target = alias.target.clone(),
                Some(DomainPackageRecord::OptionType(_) | DomainPackageRecord::ScalarType(_)) => {
                    return true;
                }
                _ => return false,
            }
        }
        false
    };
    let node_of = |node: &DeclarationKey| {
        types.iter().enumerate().find(|(_, value)| {
            value.get("identity").and_then(Value::as_str) == Some(node.node.as_str())
        })
    };
    let constraint_of = |owner: &DeclarationKey, key: &DeclarationKey| {
        let (position, node) = node_of(owner)?;
        let (index, constraint) = node
            .get("constraints")?
            .as_array()?
            .iter()
            .enumerate()
            .find(|(_, constraint)| {
                constraint.get("identity").and_then(Value::as_str) == Some(key.node.as_str())
            })?;
        Some(NodeCtx::new(
            constraint,
            format!("$.types[{position}].constraints[{index}]"),
        ))
    };
    let snapshot: Vec<DomainPackageRecord> = records.to_vec();
    for record in records.iter_mut() {
        match record {
            DomainPackageRecord::AliasType(alias) => {
                if let ValueTypeRef::Package(_) = alias.target {
                    if !alias_target_resolves(&snapshot, &alias.target) {
                        if let Some((position, node)) = node_of(&alias.key) {
                            refusals.push(
                                NodeCtx::new(node, format!("$.types[{position}]")).malformed_in(
                                    "target",
                                    "an alias's chain ends at a clock, a unit, or an Option<T> value type",
                                ),
                            );
                        }
                    }
                }
            }
            DomainPackageRecord::ValueBound(bound) => {
                if let ValueTypeRef::Package(_) = bound.target {
                    if let Some(target) = resolved(&snapshot, &bound.target) {
                        bound.target = target;
                    }
                }
            }
            _ => {}
        }
    }
    let mut seen: Vec<&ValueBoundRecord> = Vec::new();
    for record in records.iter() {
        let DomainPackageRecord::ValueBound(bound) = record else {
            continue;
        };
        let negative_clock =
            bound.target == ValueTypeRef::Clock && bound.value.numerator().is_negative();
        let crossed = seen.iter().any(|earlier| {
            earlier.target == bound.target
                && earlier.alias == bound.alias
                && earlier.upper != bound.upper
                && if bound.upper {
                    earlier.value > bound.value
                } else {
                    bound.value > earlier.value
                }
        });
        if negative_clock || crossed {
            if let Some(ctx) = constraint_of(&bound.owner, &bound.key) {
                refusals.push(ctx.malformed_in(
                    "operands",
                    if crossed {
                        "a `min` above a `max` on the same type admits no value"
                    } else {
                        "a clock bound is never negative"
                    },
                ));
            }
        }
        seen.push(bound);
    }
}

/// Resolve the authored empty identity list of a process subtype from its
/// process ancestry after every type has been read. Keeping this at the
/// package boundary makes the result independent of declaration order.
fn inherit_process_identity_fields(records: &mut [DomainPackageRecord]) {
    let process_map: HashMap<DeclarationKey, (Vec<DeclarationKey>, Vec<DeclarationKey>)> = records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::Process(process) => Some((
                process.key.clone(),
                (process.supertypes.clone(), process.identity_fields.clone()),
            )),
            _ => None,
        })
        .collect();
    let resolved: HashMap<DeclarationKey, Vec<DeclarationKey>> = process_map
        .iter()
        .map(|(key, (_, own_fields))| {
            let mut fields = own_fields.clone();
            let mut field_set: std::collections::HashSet<DeclarationKey> =
                own_fields.iter().cloned().collect();
            let mut visited = std::collections::HashSet::new();
            let mut pending: Vec<DeclarationKey> = process_map
                .get(key)
                .map(|(supertypes, _)| supertypes.iter().rev().cloned().collect())
                .unwrap_or_default();
            while let Some(supertype) = pending.pop() {
                if !visited.insert(supertype.clone()) {
                    continue;
                }
                let Some((parents, parent_fields)) = process_map.get(&supertype) else {
                    continue;
                };
                for field in parent_fields {
                    if field_set.insert(field.clone()) {
                        fields.push(field.clone());
                    }
                }
                pending.extend(parents.iter().rev().cloned());
            }
            (key.clone(), fields)
        })
        .collect();
    for record in records {
        if let DomainPackageRecord::Process(process) = record {
            if let Some(fields) = resolved.get(&process.key) {
                process.identity_fields = fields.clone();
            }
        }
    }
}

#[cfg(test)]
mod shared_package_input_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("NFR-141-AC-5", "NFR-141-AC-30")]
    #[test]
    fn shared_package_input_reuses_the_document_buffer_and_parse_cache() {
        let shared = Arc::new(
            serde_json::json!({
                "package": {"identity": "acme/orders", "version": "1"},
                "types": [],
            })
            .to_string()
            .into_bytes(),
        );
        let packages = package_input_shared([Arc::clone(&shared)])
            .expect("the shared package document is keyed");

        assert!(Arc::ptr_eq(
            packages
                .get("acme/orders")
                .expect("the document's declared identity is indexed"),
            &shared
        ));
        assert_eq!(packages.parse_count(), 1);

        let (selection, document) = admit(
            "acme/orders",
            &packages,
            fsl_foundation::IntakeLimits::default(),
        )
        .expect("the cached parse admits");
        assert_eq!(selection.identity.as_str(), "acme/orders");
        assert_eq!(document.tree()["package"]["identity"], "acme/orders");
        assert_eq!(packages.parse_count(), 1);
    }
}

#[cfg(all(test, feature = "test-heavy"))]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::ops::ControlFlow;

    /// A value that holds no other value.
    enum Scalar<'d> {
        Null,
        Bool(bool),
        Number(quire_canonical::Number<'d>),
        String(&'d str),
    }

    /// How [`Builder`] closes one node at its exit.
    enum Shape {
        /// A scalar: its value was pushed at enter.
        Leaf,
        /// An array of this many children.
        Array(usize),
        /// An object with these member names, in document order.
        Object(Vec<String>),
    }

    /// [`build`]'s walk (ADR-030): a node's exit closes it from the values its
    /// children's exits left on `results`, so a tree of any depth builds on a
    /// constant native stack.
    struct Builder<'d, T, E, S, A, O> {
        scalar: S,
        array: A,
        object: O,
        results: Vec<T>,
        nodes: std::marker::PhantomData<(&'d (), E)>,
    }

    impl<T, E, S, A, O> Builder<'_, T, E, S, A, O> {
        /// The last `count` finished values, in document order.
        fn take(&mut self, count: usize) -> Vec<T> {
            let from = self.results.len().saturating_sub(count);
            self.results.split_off(from)
        }
    }

    impl<'d, T, E, S, A, O> filament_walk::Walk for Builder<'d, T, E, S, A, O>
    where
        S: FnMut(Scalar<'d>) -> Result<T, E>,
        A: Fn(Vec<T>) -> T,
        O: Fn(Vec<(String, T)>) -> T,
    {
        type Node = quire_canonical::NodeRef<'d>;
        type Frame = Shape;
        type Stop = E;

        fn enter(
            &mut self,
            node: quire_canonical::NodeRef<'d>,
            children: &mut filament_walk::Children<'_, quire_canonical::NodeRef<'d>>,
        ) -> ControlFlow<E, Shape> {
            let leaf = match node.node() {
                Node::Array(items) => {
                    let count = items.len();
                    children.extend(items);
                    return ControlFlow::Continue(Shape::Array(count));
                }
                Node::Object(members) => {
                    let mut names = Vec::with_capacity(members.len());
                    for (name, member) in members {
                        names.push(name.to_owned());
                        children.push(member);
                    }
                    return ControlFlow::Continue(Shape::Object(names));
                }
                Node::Null => Scalar::Null,
                Node::Bool(value) => Scalar::Bool(value),
                Node::Number(number) => Scalar::Number(number),
                Node::String(text) => Scalar::String(text),
            };
            match (self.scalar)(leaf) {
                Ok(value) => {
                    self.results.push(value);
                    ControlFlow::Continue(Shape::Leaf)
                }
                Err(error) => ControlFlow::Break(error),
            }
        }

        fn exit(&mut self, shape: Shape) -> ControlFlow<E> {
            let closed = match shape {
                Shape::Leaf => return ControlFlow::Continue(()),
                Shape::Array(count) => {
                    let items = self.take(count);
                    (self.array)(items)
                }
                Shape::Object(names) => {
                    let values = self.take(names.len());
                    (self.object)(names.into_iter().zip(values).collect())
                }
            };
            self.results.push(closed);
            ControlFlow::Continue(())
        }
    }

    /// `root` as a tree of `T`, built by a [`Builder`] walk. `scalar` makes a `T`
    /// from a null, boolean, number or string; `array` and `object` close a
    /// container from its finished children, in document order. The first
    /// `scalar` error ends the build, after `discard` has taken every finished
    /// value the walk holds.
    fn build<'d, T, E>(
        root: quire_canonical::NodeRef<'d>,
        scalar: impl FnMut(Scalar<'d>) -> Result<T, E>,
        array: impl Fn(Vec<T>) -> T,
        object: impl Fn(Vec<(String, T)>) -> T,
        discard: impl Fn(T),
    ) -> Result<T, BuildFault<E>> {
        let mut builder = Builder {
            scalar,
            array,
            object,
            results: Vec::new(),
            nodes: std::marker::PhantomData,
        };
        match filament_walk::walk(&mut builder, root) {
            ControlFlow::Continue(()) => builder.results.pop().ok_or(BuildFault::Empty),
            ControlFlow::Break(error) => {
                builder.results.into_iter().for_each(discard);
                Err(BuildFault::Scalar(error))
            }
        }
    }

    /// `node` as `agent-ix-semantic-ir`'s `Json`, each number by its lexeme.
    fn json_of(
        node: quire_canonical::NodeRef<'_>,
    ) -> Result<agent_ix_semantic_ir::json::Json, BuildFault<std::convert::Infallible>> {
        use agent_ix_semantic_ir::json::Json;
        build(
            node,
            |leaf| {
                Ok(match leaf {
                    Scalar::Null => Json::Null,
                    Scalar::Bool(value) => Json::Bool(value),
                    Scalar::Number(number) => Json::Number(number.text().to_owned()),
                    Scalar::String(text) => Json::Str(text.to_owned()),
                })
            },
            Json::Array,
            Json::Object,
            drop,
        )
    }

    /// `node` as a `serde_json::Value`, or the first number lexeme `serde_json`
    /// cannot represent. The tree drops through [`quire_canonical::drop_value`]:
    /// `Value`'s own drop recurses once per level.
    fn value_of(node: quire_canonical::NodeRef<'_>) -> Result<Value, BuildFault<&str>> {
        build(
            node,
            |leaf| {
                Ok(match leaf {
                    Scalar::Null => Value::Null,
                    Scalar::Bool(value) => Value::Bool(value),
                    Scalar::Number(number) => {
                        let lexeme = number.text();
                        let parsed: serde_json::Number = lexeme.parse().map_err(|_| lexeme)?;
                        // serde_json's float parser can land one unit in the last
                        // place off; the tree takes the correctly rounded double
                        // `quire_canonical` reads.
                        Value::Number(if parsed.is_f64() {
                            serde_json::Number::from_f64(number.value()).ok_or(lexeme)?
                        } else {
                            parsed
                        })
                    }
                    Scalar::String(text) => Value::String(text.to_owned()),
                })
            },
            Value::Array,
            |members| Value::Object(members.into_iter().collect()),
            quire_canonical::drop_value,
        )
    }

    #[trace("FR-506-AC-1")]
    #[test]
    fn source_record_count_excludes_nested_operation_members_and_variant_cases() {
        let document = serde_json::json!({
            "types": [{
                "fields": [{}],
                "operations": [{
                    "params": [{}],
                    "returns": {},
                    "frame": {
                        "modifies": [{}],
                        "creates": [{}],
                        "deletes": [{}],
                    },
                }],
                "variants": [{}, {}],
            }],
            "populations": [{}],
        });

        assert_eq!(source_record_count(&document), 4);
    }

    fn normalization_diagnostic_document(meaning: &str, target: &str) -> PackageDocument {
        let tree = serde_json::json!({
            "constructs": [{"kind": {"module": "test", "name": "T"}, "construct": {"meaning": meaning}}],
            "types": [
                {"identity": "ix://test/Child", "kind": {"module": "test", "name": "T"},
                 "supertypes": ["ix://test/Base"],
                 "operations": [{"identity": "ix://test/Child/m", "redefines": target}]},
                {"identity": "ix://test/Base", "kind": {"module": "test", "name": "T"},
                 "fields": [{"identity": "ix://test/Base/f"}],
                 "operations": [{"identity": "ix://test/Base/m"}]}
            ]
        });
        parse_document(&serde_json::to_vec(&tree).expect("the diagnostic document encodes"))
    }

    fn normalization_diagnostic(
        code: &'static str,
        pointer: &str,
    ) -> agent_ix_semantic_ir::diag::Located {
        agent_ix_semantic_ir::diag::Located {
            code,
            pointer: pointer.to_owned(),
            severity: agent_ix_semantic_ir::diag::Severity::Error,
            message: "structural obligation".to_owned(),
            owner: "ix://test/Child".to_owned(),
            blocking: true,
            locus: None,
        }
    }

    #[trace("FR-082-AC-2", "FR-056-AC-33")]
    #[test]
    fn normalization_diagnostic_rows_defer_only_the_owned_structural_obligation() {
        use agent_ix_semantic_ir::constructs::{
            CONSTRUCT_TARGET_KIND, SUPERTYPE_CYCLE, UNRESOLVED_FEATURE_REF,
        };
        for (code, meaning, member) in [
            (CONSTRUCT_TARGET_KIND, meaning::PROCESS, "supertypes/0"),
            (SUPERTYPE_CYCLE, meaning::PROCESS, "supertypes"),
            (SUPERTYPE_CYCLE, meaning::RECORD_VALUE_TYPE, "supertypes"),
            (SUPERTYPE_CYCLE, meaning::EVENT_TYPE, "supertypes"),
            (SUPERTYPE_CYCLE, meaning::STATE_MACHINE, "supertypes"),
            (SUPERTYPE_CYCLE, meaning::OBJECT_TYPE, "supertypes"),
            (
                UNRESOLVED_FEATURE_REF,
                meaning::OBJECT_TYPE,
                "operations/0/redefines",
            ),
        ] {
            let document = normalization_diagnostic_document(meaning, "ix://test/Base/m");
            let diagnostic = normalization_diagnostic(code, &format!("/ir/types/0/{member}"));
            assert!(
                process_subtype_generalization_schema_diagnostic(&document, &diagnostic),
                "{code} {meaning} {member} is owned by the typed normalizer"
            );
        }
    }

    #[trace("FR-082-AC-2", "FR-056-AC-33")]
    #[test]
    fn normalization_diagnostic_rows_retain_unknown_wrong_kind_and_unrelated_diagnostics() {
        use agent_ix_semantic_ir::constructs::{
            CONSTRUCT_TARGET_KIND, SUPERTYPE_CYCLE, UNRESOLVED_FEATURE_REF,
        };
        for (code, meaning, pointer, target) in [
            (
                UNRESOLVED_FEATURE_REF,
                meaning::OBJECT_TYPE,
                "/ir/types/0/operations/0/redefines",
                "ix://test/Missing/m",
            ),
            (
                UNRESOLVED_FEATURE_REF,
                meaning::OBJECT_TYPE,
                "/ir/types/0/operations/0/redefines",
                "ix://test/Base/f",
            ),
            (
                UNRESOLVED_FEATURE_REF,
                meaning::RECORD_VALUE_TYPE,
                "/ir/types/0/operations/0/redefines",
                "ix://test/Base/m",
            ),
            (
                CONSTRUCT_TARGET_KIND,
                meaning::OBJECT_TYPE,
                "/ir/types/0/supertypes/0",
                "ix://test/Base/m",
            ),
            (
                SUPERTYPE_CYCLE,
                meaning::OBJECT_TYPE,
                "/ir/types/0/fields/0",
                "ix://test/Base/m",
            ),
            (
                SUPERTYPE_CYCLE,
                meaning::OBJECT_TYPE,
                "/ir/types/0/supertypes/0/extra",
                "ix://test/Base/m",
            ),
            (
                SUPERTYPE_CYCLE,
                meaning::OBJECT_TYPE,
                "/ir/types/0/supertypes/9",
                "ix://test/Base/m",
            ),
            (
                UNRESOLVED_FEATURE_REF,
                meaning::OBJECT_TYPE,
                "/ir/types/0/operations/9/redefines",
                "ix://test/Base/m",
            ),
            (
                UNRESOLVED_FEATURE_REF,
                meaning::OBJECT_TYPE,
                "/ir/types/0/operations/0/redefines/extra",
                "ix://test/Base/m",
            ),
            (
                UNRESOLVED_FEATURE_REF,
                meaning::OBJECT_TYPE,
                "/ir/types/9/operations/0/redefines",
                "ix://test/Base/m",
            ),
            (
                UNRESOLVED_FEATURE_REF,
                meaning::OBJECT_TYPE,
                "/types/0/operations/0/redefines",
                "ix://test/Base/m",
            ),
        ] {
            let document = normalization_diagnostic_document(meaning, target);
            let diagnostic = normalization_diagnostic(code, pointer);
            assert!(
                !process_subtype_generalization_schema_diagnostic(&document, &diagnostic),
                "{code} {meaning} {pointer} targeting {target} keeps its admission diagnostic"
            );
        }
    }

    #[trace("FR-056-AC-67")]
    #[test]
    fn decimal_alias_walk_handles_long_chains_and_stops_cycles() {
        const ALIASES: usize = 4096;
        let package = "test/decimal-chain";
        let identity = |position: usize| format!("ix://{package}/A{position}");
        let mut types = (0..ALIASES)
            .map(|position| {
                let target = if position + 1 == ALIASES {
                    "ix://filament/native/Decimal".to_owned()
                } else {
                    identity(position + 1)
                };
                let mut value = serde_json::json!({
                    "identity": identity(position),
                    "kind": "alias",
                    "target": target,
                    "constraints": [],
                });
                if position + 1 == ALIASES {
                    value["decimal"] = serde_json::json!({"precision": 5, "scale": 2});
                }
                value
            })
            .collect::<Vec<_>>();
        let positions = types
            .iter()
            .enumerate()
            .map(|(position, value)| {
                (
                    value["identity"].as_str().expect("identity").to_owned(),
                    position,
                )
            })
            .collect();
        let cache = std::cell::RefCell::new(HashMap::new());

        let decimal = decimal_type_for_identity(package, &types, &positions, &cache, &identity(0))
            .expect("long Decimal alias chain reads")
            .expect("the chain reaches the policy-carrying native Decimal alias");
        assert_eq!(decimal.lower(), &Integer::from(-99_999_i64));
        assert_eq!(decimal.upper(), &Integer::from(99_999_i64));

        types[ALIASES - 1]["target"] = identity(0).into();
        types[ALIASES - 1]
            .as_object_mut()
            .expect("alias")
            .remove("decimal");
        let cyclic_positions = types
            .iter()
            .enumerate()
            .map(|(position, value)| {
                (
                    value["identity"].as_str().expect("identity").to_owned(),
                    position,
                )
            })
            .collect();
        let cyclic_cache = std::cell::RefCell::new(HashMap::new());
        assert!(decimal_type_for_identity(
            package,
            &types,
            &cyclic_positions,
            &cyclic_cache,
            &identity(0),
        )
        .expect("a cycle is a non-Decimal result for the ordinary alias-cycle refusal")
        .is_none());
    }

    #[trace("FSpec-FR-154-AC-39", "FSpec-FR-154-AC-40", "FSpec-FR-154-AC-41")]
    #[test]
    fn reads_option_value_type_and_refuses_invalid_inner_shape() {
        let meanings = HashMap::new();
        let shapes = HashMap::new();
        let type_meanings = HashMap::new();
        let rational_types = std::collections::BTreeSet::new();
        let reader = TypeNodeReader {
            package: "acme/orders",
            raw_types: &[],
            type_positions: HashMap::new(),
            decimal_type_cache: std::cell::RefCell::new(HashMap::new()),
            meanings: &meanings,
            shapes: &shapes,
            type_meanings: &type_meanings,
            rational_types: &rational_types,
            unbounded_rationals: &std::collections::BTreeSet::new(),
            semantic: None,
        };
        let read = |value: Value| read_type_node(&reader, &value, "$.types[0]", &mut Vec::new());
        let records = read(serde_json::json!({
            "identity": "ix://acme/orders/OptInt",
            "kind": "option",
            "inner": "ix://filament/native/Integer",
            "fields": [], "operations": [], "relationships": [],
            "supertypes": [], "constraints": []
        }))
        .expect("an option over a native value is admitted by the FSL reader");
        assert_eq!(
            records,
            vec![DomainPackageRecord::OptionType(OptionTypeRecord {
                key: declaration_key("acme/orders", "ix://acme/orders/OptInt"),
                inner: ValueTypeRef::Native(NativeValueType::Integer),
            })]
        );

        for malformed in [
            serde_json::json!({
                "identity": "ix://acme/orders/OptInt", "kind": "option",
                "fields": [], "operations": [], "relationships": [],
                "supertypes": [], "constraints": []
            }),
            serde_json::json!({
                "identity": "ix://acme/orders/OptInt", "kind": "option",
                "inner": null, "fields": [], "operations": [], "relationships": [],
                "supertypes": [], "constraints": []
            }),
            serde_json::json!({
                "identity": "ix://acme/orders/OptInt", "kind": "option",
                "inner": "ix://filament/native/Clock", "fields": [], "operations": [],
                "relationships": [], "supertypes": [], "constraints": []
            }),
        ] {
            assert!(read(malformed).is_err());
        }
    }

    fn option_wire_document(inner: Option<Value>) -> Value {
        let mut option_definition = serde_json::json!({});
        if let Some(inner) = inner {
            option_definition["inner"] = inner;
        }
        let mut required_option = wire_field(
            "ix://acme/optionals/Holder/a",
            "a",
            "ix://acme/optionals/OptInt",
        );
        required_option["presence"] = serde_json::json!("required");
        required_option["multiplicity"] = serde_json::json!({
            "lower": 1, "upper": 1, "ordered": false, "unique": true
        });
        let mut optional_integer = wire_field(
            "ix://acme/optionals/Holder/b",
            "b",
            "ix://filament/native/Integer",
        );
        optional_integer["multiplicity"] = serde_json::json!({
            "lower": 1, "upper": 1, "ordered": false, "unique": true
        });
        let mut operation_parameter = wire_field(
            "ix://acme/optionals/Holder/read/value",
            "value",
            "ix://acme/optionals/OptInt",
        );
        operation_parameter["presence"] = serde_json::json!("required");
        operation_parameter["multiplicity"] = serde_json::json!({
            "lower": 1, "upper": 1, "ordered": false, "unique": true
        });
        wire_envelope(
            "acme/optionals",
            serde_json::json!([wire_construct(
                "acme/optionals",
                "holder",
                meaning::OBJECT_TYPE,
                serde_json::json!({}),
            )]),
            serde_json::json!([
                wire_type(
                    "ix://acme/optionals/OptInt",
                    serde_json::json!("option"),
                    option_definition,
                ),
                wire_type(
                    "ix://acme/optionals/Holder",
                    serde_json::json!({"module": "acme/optionals", "name": "holder"}),
                    serde_json::json!({
                        "supertypes": [],
                        "fields": [required_option, optional_integer],
                        "operations": [{
                            "identity": "ix://acme/optionals/Holder/read",
                            "name": "read",
                            "params": [operation_parameter],
                            "returns": {
                                "typeRef": "ix://acme/optionals/OptInt",
                                "nullable": false,
                                "multiplicity": {
                                    "lower": 1, "upper": 1,
                                    "ordered": false, "unique": true
                                }
                            },
                            "pre": [], "post": [],
                            "origin": {
                                "generated": {
                                    "generatorIdentity": "ix://acme/optionals/Holder/read",
                                    "generatorVersion": "1.0.0",
                                    "inputIdentities": ["ix://acme/optionals/Holder/read"],
                                }
                            },
                        }],
                    }),
                ),
                wire_type(
                    "ix://acme/optionals/AliasOpt",
                    serde_json::json!("alias"),
                    serde_json::json!({"target": "ix://acme/optionals/OptInt"}),
                ),
                wire_type(
                    "ix://acme/optionals/SequenceOpt",
                    serde_json::json!("sequence"),
                    serde_json::json!({"items": "ix://acme/optionals/OptInt"}),
                ),
                wire_type(
                    "ix://acme/optionals/OptMs",
                    serde_json::json!("option"),
                    serde_json::json!({"inner": "ix://filament/unit/ms"}),
                ),
            ]),
        )
    }

    /// FSpec FR-154-AC-39: a map type's `values` may be an option value type.
    #[trace("FSpec-FR-154-AC-39", "FSpec-FR-154-AC-48")]
    #[test]
    fn a_map_type_may_hold_an_option_value_type() {
        let mut document =
            option_wire_document(Some(serde_json::json!("ix://filament/native/Integer")));
        document["types"].as_array_mut().expect("types").push(wire_type(
            "ix://acme/optionals/MapOpt",
            serde_json::json!("map"),
            serde_json::json!({"keys": "ix://filament/native/Text", "values": "ix://acme/optionals/OptInt", "bound": {"lower": 0}}),
        ));
        let records = read_unvalidated(
            "acme/optionals",
            &parse_document(document.to_string().as_bytes()),
        )
        .expect("a map over an option reads");
        assert!(records.iter().any(|record| matches!(
            record,
            DomainPackageRecord::MapType(map)
                if map.values == ValueTypeRef::Package(declaration_key(
                    "acme/optionals",
                    "ix://acme/optionals/OptInt",
                ))
        )));
    }

    /// FR-230-AC-23: a map type whose `values` is `ix://filament/native/Clock`
    /// reads as a `MapTypeRecord` of clock values.
    #[trace("FR-230-AC-23")]
    #[test]
    fn reads_a_map_type_over_clock_as_a_clock_valued_record() {
        let mut document =
            option_wire_document(Some(serde_json::json!("ix://filament/native/Integer")));
        document["types"]
            .as_array_mut()
            .expect("types")
            .push(wire_type(
                "ix://acme/optionals/TickMap",
                serde_json::json!("map"),
                serde_json::json!({"keys": "ix://filament/native/Text", "values": "ix://filament/native/Clock", "bound": {"lower": 0}}),
            ));
        let records = read_unvalidated(
            "acme/optionals",
            &parse_document(document.to_string().as_bytes()),
        )
        .expect("a map over Clock reads");
        let values: Vec<_> = records
            .iter()
            .filter_map(|record| match record {
                DomainPackageRecord::MapType(map)
                    if map.key.node == "ix://acme/optionals/TickMap" =>
                {
                    Some(&map.values)
                }
                _ => None,
            })
            .collect();
        assert_eq!(values, [&ValueTypeRef::Clock]);
    }

    #[trace("FSpec-FR-154-AC-39", "FSpec-FR-322-AC-298")]
    #[test]
    fn reads_option_and_presence_spellings_through_read_records() {
        let document = parse_document(
            option_wire_document(Some(serde_json::json!("ix://filament/native/Integer")))
                .to_string()
                .as_bytes(),
        );
        let records = read_records("acme/optionals", &document)
            .expect("the production reader admits the option type through the FCD document");
        assert!(records.iter().any(|record| matches!(
            record,
            DomainPackageRecord::OptionType(option)
                if option.inner == ValueTypeRef::Native(NativeValueType::Integer)
        )));
        let fields: Vec<_> = records
            .iter()
            .filter_map(|record| match record {
                DomainPackageRecord::FieldMember(field) => Some(field),
                _ => None,
            })
            .collect();
        assert_eq!(fields.len(), 2);
        assert_eq!(
            fields[0].value_type,
            ValueTypeRef::Package(declaration_key(
                "acme/optionals",
                "ix://acme/optionals/OptInt",
            ))
        );
        assert_eq!(fields[0].presence, Presence::Required);
        assert_eq!(
            fields[1].value_type,
            ValueTypeRef::Native(NativeValueType::Integer)
        );
        assert_eq!(fields[1].presence, Presence::Optional);
        assert!(records.iter().any(|record| matches!(
            record,
            DomainPackageRecord::AliasType(alias)
                if alias.target == ValueTypeRef::Package(declaration_key(
                    "acme/optionals",
                    "ix://acme/optionals/OptInt",
                ))
        )));
        assert!(records.iter().any(|record| matches!(
            record,
            DomainPackageRecord::SequenceType(sequence)
                if sequence.items == ValueTypeRef::Package(declaration_key(
                    "acme/optionals",
                    "ix://acme/optionals/OptInt",
                ))
        )));
        assert!(records.iter().any(|record| matches!(
            record,
            DomainPackageRecord::OptionType(option)
                if option.inner == ValueTypeRef::Unit("ms".to_owned())
        )));
        let operation = records
            .iter()
            .find_map(|record| match record {
                DomainPackageRecord::OperationMember(operation) => Some(operation),
                _ => None,
            })
            .expect("the option-typed operation is read");
        assert_eq!(operation.parameters.len(), 1);
        assert_eq!(operation.parameters[0].presence, Presence::Required);
        assert_eq!(
            operation.parameters[0].value_type,
            ValueTypeRef::Package(declaration_key(
                "acme/optionals",
                "ix://acme/optionals/OptInt",
            ))
        );
        assert_eq!(
            operation.result.as_ref().map(|result| &result.value_type),
            Some(&ValueTypeRef::Package(declaration_key(
                "acme/optionals",
                "ix://acme/optionals/OptInt",
            )))
        );
    }

    #[trace("FR-056-AC-65", "FSpec-FR-154-AC-40")]
    #[test]
    fn operation_parameter_presence_is_required_and_rejects_unknown_values() {
        let mut document =
            option_wire_document(Some(serde_json::json!("ix://filament/native/Integer")));
        document["types"][1]["operations"][0]["params"][0]["typeRef"] =
            serde_json::json!("ix://filament/native/Integer");
        document["types"][1]["operations"][0]["params"][0]["presence"] =
            serde_json::json!("optional");
        let records = read_unvalidated(
            "acme/optionals",
            &parse_document(document.to_string().as_bytes()),
        )
        .expect("optional presence is read from the operation parameter");
        assert!(records.iter().any(|record| matches!(
            record,
            DomainPackageRecord::OperationMember(operation)
                if operation.parameters[0].presence == Presence::Optional
        )));

        let mut optional_option =
            option_wire_document(Some(serde_json::json!("ix://filament/native/Integer")));
        optional_option["types"][1]["operations"][0]["params"][0]["presence"] =
            serde_json::json!("optional");
        let refusals = read_records(
            "acme/optionals",
            &parse_document(optional_option.to_string().as_bytes()),
        )
        .expect_err("optional presence cannot wrap an Option<T> parameter twice");
        assert!(
            refusals.iter().any(|refusal| {
                refusal.code == Code::InvalidModelBinding
                    && matches!(
                        &refusal.cause,
                        ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                            if node == "ix://acme/optionals/Holder/read/value"
                                && *member == MemberPath::type_definition()
                                    .name("operations")
                                    .index(0)
                                    .name("params")
                                    .index(0)
                                    .name("presence")
                    )
            }),
            "{refusals:?}"
        );

        let required_option =
            option_wire_document(Some(serde_json::json!("ix://filament/native/Integer")));
        let records = read_records(
            "acme/optionals",
            &parse_document(required_option.to_string().as_bytes()),
        )
        .expect("a required Option<T> parameter is admitted");
        assert!(
            records.iter().any(|record| matches!(
                record,
                DomainPackageRecord::OperationMember(operation)
                    if operation.parameters.len() == 1
                        && operation.parameters[0].presence == Presence::Required
                        && operation.parameters[0].value_type
                            == ValueTypeRef::Package(declaration_key(
                                "acme/optionals",
                                "ix://acme/optionals/OptInt",
                            ))
            )),
            "{records:?}"
        );

        for invalid_presence in [serde_json::Value::Null, serde_json::json!("sometimes")] {
            let mut invalid =
                option_wire_document(Some(serde_json::json!("ix://filament/native/Integer")));
            invalid["types"][1]["operations"][0]["params"][0]["typeRef"] =
                serde_json::json!("ix://filament/native/Integer");
            invalid["types"][1]["operations"][0]["params"][0]["presence"] = invalid_presence;
            let refusals = read_unvalidated(
                "acme/optionals",
                &parse_document(invalid.to_string().as_bytes()),
            )
            .expect_err("unknown parameter presence refuses");
            assert!(matches!(
                &refusals[0].cause,
                ModelRefusalCause::IntakeMalformedDeclaration { member, .. }
                    if *member == MemberPath::from_document_location(
                        "$.types[1].operations[0].params[0]",
                    ).name("presence")
            ));
        }
    }

    #[trace("FSpec-FR-154-AC-41")]
    #[test]
    fn option_inner_failures_keep_typed_malformed_and_missing_name_results() {
        for inner in [
            None,
            Some(Value::Null),
            Some(serde_json::json!(7)),
            Some(serde_json::json!({"ref": "x"})),
            Some(serde_json::json!("")),
            Some(serde_json::json!(["ix://filament/native/Integer"])),
            Some(serde_json::json!([
                "ix://filament/native/Integer",
                "ix://filament/native/Boolean"
            ])),
            Some(serde_json::json!([])),
            Some(serde_json::json!("Integer")),
            Some(serde_json::json!("ix://filament/native/Int")),
            Some(serde_json::json!("ix://filament/native/Clock")),
            Some(serde_json::json!("ix://acme/optionals/OptInt")),
        ] {
            let document = parse_document(option_wire_document(inner).to_string().as_bytes());
            let refusals = read_records("acme/optionals", &document)
                .expect_err("a malformed option inner must refuse");
            assert!(
                refusals.iter().any(|refusal| {
                    refusal.code == Code::InvalidModelBinding
                        && matches!(
                            &refusal.cause,
                            ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                                if node == "ix://acme/optionals/OptInt"
                                    && *member == MemberPath::type_definition().name("inner")
                        )
                }),
                "{refusals:?}"
            );
        }

        let document = parse_document(
            option_wire_document(Some(serde_json::json!("ix://acme/optionals/Missing")))
                .to_string()
                .as_bytes(),
        );
        let refusals = read_records("acme/optionals", &document)
            .expect_err("an unresolved package inner is a missing declaration");
        assert!(
            refusals.iter().any(|refusal| {
                refusal.code == Code::MissingDeclaration
                    && matches!(
                        &refusal.cause,
                        ModelRefusalCause::IntakeMissingDeclaration { node, reference, member, .. }
                            if node == "ix://acme/optionals/OptInt"
                                && reference == "ix://acme/optionals/Missing"
                                && *member == MemberPath::type_definition().name("inner")
                    )
            }),
            "{refusals:?}"
        );

        let mut invalid_presence =
            option_wire_document(Some(serde_json::json!("ix://filament/native/Integer")));
        invalid_presence["types"][1]["fields"][0]["presence"] = serde_json::json!("optional");
        let document = parse_document(invalid_presence.to_string().as_bytes());
        let refusals = read_records("acme/optionals", &document)
            .expect_err("a field cannot spell Option<Option<T>> through presence");
        assert!(
            refusals.iter().any(|refusal| {
                refusal.code == Code::InvalidModelBinding
                    && matches!(
                        &refusal.cause,
                        ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                            if node == "ix://acme/optionals/Holder/a"
                                && *member == MemberPath::new(MemberRoot::Field).name("presence")
                    )
            }),
            "{refusals:?}"
        );
    }

    /// FSpec FR-154-AC-33: package intake retains a tuple declaration and
    /// each ordinal position's value type in authored product order.
    #[ix_trace_rs::trace("FSpec-FR-154-AC-33")]
    #[test]
    fn reads_tuple_value_type_positions_by_ordinal() {
        let value = serde_json::json!({
            "positions": [
                {
                    "identity": "ix://acme/orders/Pair/p0",
                    "typeRef": "ix://filament/native/Boolean"
                },
                {
                    "identity": "ix://acme/orders/Pair/p1",
                    "typeRef": "ix://filament/native/Integer"
                }
            ]
        });
        let mut records = Vec::new();
        read_tuple_value_type(
            "acme/orders",
            &value,
            "ix://acme/orders/Pair",
            "types[0]",
            Some("tuple"),
            &TypeSets {
                meanings: &HashMap::new(),
                unbounded_rationals: &std::collections::BTreeSet::new(),
            },
            &mut records,
        )
        .expect("the closed, ordered tuple form is admitted");
        assert_eq!(
            records,
            vec![
                DomainPackageRecord::TupleValueType(TupleValueTypeRecord {
                    key: declaration_key("acme/orders", "ix://acme/orders/Pair"),
                }),
                DomainPackageRecord::TuplePosition(TuplePositionRecord {
                    key: declaration_key("acme/orders", "ix://acme/orders/Pair/p0"),
                    owner: declaration_key("acme/orders", "ix://acme/orders/Pair"),
                    ordinal: 0,
                    value_type: ValueTypeRef::Native(NativeValueType::Boolean),
                }),
                DomainPackageRecord::TuplePosition(TuplePositionRecord {
                    key: declaration_key("acme/orders", "ix://acme/orders/Pair/p1"),
                    owner: declaration_key("acme/orders", "ix://acme/orders/Pair"),
                    ordinal: 1,
                    value_type: ValueTypeRef::Native(NativeValueType::Integer),
                }),
            ]
        );
    }

    /// FR-103-AC-2: a `modifies` entry naming a systems connection (a
    /// relationship with no slot in a type's `relationships` array) is not a
    /// navigation relationship, so it refuses `malformed-declaration`, while
    /// the same record read from a type's array is granted.
    #[trace("FR-103-AC-2")]
    #[test]
    fn a_modifies_entry_naming_a_connection_refuses_and_a_navigation_relationship_resolves() {
        use crate::model::domain_package::{
            DeclaredSlot, RelationshipDirection, RelationshipEnd, RelationshipRecord,
        };
        let end = |node: &str| RelationshipEnd {
            type_identity: DeclarationKey::fixture(node),
            role: None,
            multiplicity: None,
        };
        let relationship = |declared_at| {
            DomainPackageRecord::Relationship(RelationshipRecord {
                key: DeclarationKey::fixture("R"),
                declared_at,
                source: end("A"),
                target: end("B"),
                direction: RelationshipDirection::SourceToTarget,
            })
        };
        let frame = PendingFrame {
            operation: DeclarationKey::fixture("A/op"),
            node: "A/op".to_owned(),
            artifact: None,
            span: None,
            modifies: vec![("R".to_owned(), "$.frame.modifies[0]".to_owned())],
            creates: Vec::new(),
            deletes: Vec::new(),
            receiver_type: None,
            modifies_receiver: Vec::new(),
            deletes_receiver: false,
            deletes_parameters: Vec::new(),
            parameters: Vec::new(),
        };
        let connection = relationship(None);
        let records = [connection];
        let index = FrameIndex::of(&records);
        let refusal = resolve_frame("test/orders", &index, &frame)
            .expect_err("a connection is not grantable");
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        assert!(matches!(
            refusal.cause,
            ModelRefusalCause::FrameEntryMalformed { .. }
        ));

        let navigation = relationship(Some(DeclaredSlot {
            owner: DeclarationKey::fixture("A"),
            index: 0,
        }));
        let records = [navigation];
        let index = FrameIndex::of(&records);
        let effect = resolve_frame("test/orders", &index, &frame)
            .expect("a navigation relationship is grantable");
        assert_eq!(effect.modifies, vec![declaration_key("test/orders", "R")]);
    }

    /// TC-1043 I10 to I12: the reader's own member-shape contract for a
    /// frame (the semantic-IR schema refuses these documents first through
    /// the full pipeline, so they are read directly here), each refused at
    /// the member before any entry is read.
    #[ix_trace_rs::trace("TC-1043", "FR-154-AC-8")]
    #[test]
    fn a_malformed_frame_member_refuses_at_the_member() {
        let cases = [
            (
                serde_json::json!({
                    "modifies": [], "creates": [], "deletes": [], "deletes_receiver": "yes"
                }),
                "frame.deletes_receiver",
            ),
            (
                serde_json::json!({
                    "modifies": [], "creates": [], "deletes": [], "modifies_self": []
                }),
                "frame.modifies_self",
            ),
            (
                serde_json::json!({"modifies": [], "creates": []}),
                "frame.deletes",
            ),
            (
                serde_json::json!({
                    "modifies": [], "creates": [], "deletes": [],
                    "deletes_parameters": [1]
                }),
                "deletes_parameters[0]",
            ),
        ];
        for (frame, member) in cases {
            let owner_value = serde_json::json!({"clauses": []});
            let owner = NodeCtx::new(&owner_value, "$.types[0]");
            let operation = serde_json::json!({
                "identity": "ix://test/orders/Order/t",
                "name": "t",
                "params": [],
                "pre": [],
                "post": [],
                "frame": frame,
            });
            let mut pending = Vec::new();
            let refusal = read_operation_member(
                "test/orders",
                "ix://test/orders/Order",
                &owner,
                &NodeCtx::new(&operation, "$.types[0].operations[0]"),
                OperationReceiver::Object,
                OperationNames::Validated,
                &mut pending,
            )
            .expect_err("a malformed frame member refuses");
            assert_eq!(refusal.code, Code::InvalidModelBinding, "{member}");
            assert!(
                matches!(
                    refusal.cause,
                    ModelRefusalCause::IntakeMalformedDeclaration { .. }
                ),
                "{member}: {:?}",
                refusal.cause
            );
            assert!(
                refusal.detail.contains(member),
                "{member}: {}",
                refusal.detail
            );
            assert!(pending.is_empty(), "{member}: no frame is queued");
        }
    }

    /// Test document bytes through intake's one parse.
    fn parse_document(bytes: &[u8]) -> PackageDocument {
        PackageDocument::parse(bytes, fsl_foundation::IntakeLimits::default())
            .expect("the test document parses as JSON")
    }

    fn package_bytes(identity: &str, version: &str) -> Vec<u8> {
        serde_json::json!({
            "contractVersion": "2.0.0",
            "package": {"identity": identity, "version": version},
        })
        .to_string()
        .into_bytes()
    }

    fn supplied(documents: &[&[u8]]) -> PackageInput {
        package_input(documents.iter().copied()).expect("the test documents key")
    }

    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn admits_a_package_selected_by_identity_and_reads_its_version() {
        let bytes = package_bytes("acme/orders", "7");
        let map = supplied(&[&bytes]);
        let (package_ref, document) =
            admit("acme/orders", &map, fsl_foundation::IntakeLimits::default()).unwrap();
        assert_eq!(package_ref.identity, "acme/orders");
        assert_eq!(
            document.tree(),
            &serde_json::from_slice::<Value>(&bytes).unwrap()
        );
    }

    /// FR-056-AC-2: appending an input that holds an identity this one holds
    /// is the typed duplicate-identity refusal.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn appending_a_held_identity_is_the_typed_duplicate_refusal() {
        let mut held = PackageInput::new();
        held.insert(
            "acme/orders".to_owned(),
            Arc::new(package_bytes("acme/orders", "1")),
        );
        let other = held.clone();
        assert_eq!(
            held.append(other),
            Err(DuplicatePackageIdentity("acme/orders".to_owned()))
        );
    }

    /// FR-056-AC-16: a bound that is no canonical decimal integer is the
    /// typed bound-operand refusal naming the keyword and the written text.
    #[trace("TC-911", "FR-056-AC-16")]
    #[test]
    fn a_non_canonical_bound_is_the_typed_bound_operand_refusal() {
        assert_eq!(
            bound_operand(&serde_json::json!("007"), "min"),
            Err(BoundOperandError::NotCanonical {
                text: "007".to_owned(),
                keyword: "min".to_owned(),
            })
        );
        assert_eq!(
            bound_operand(&serde_json::json!(true), "min"),
            Err(BoundOperandError::NotAnInteger)
        );
    }

    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_selection_no_document_is_supplied_for() {
        let refusal = admit(
            "acme/orders",
            &PackageInput::new(),
            fsl_foundation::IntakeLimits::default(),
        )
        .unwrap_err();
        assert_eq!(
            refusal,
            ModelRefusal {
                code: Code::MissingImport,
                cause: ModelRefusalCause::MissingSelection {
                    identity: "acme/orders".to_owned(),
                },
                detail: "no domain package supplied for identity \"acme/orders\"; supply it with \
                         --model acme/orders=<file> on fsl check or in the request's `models` member"
                    .to_owned(),
            }
        );
    }

    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_document_supplied_under_another_identity() {
        let mut map = PackageInput::new();
        map.insert(
            "acme/orders".to_owned(),
            Arc::new(package_bytes("acme/other", "1")),
        );
        let refusal =
            admit("acme/orders", &map, fsl_foundation::IntakeLimits::default()).unwrap_err();
        assert_eq!(
            refusal,
            ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::WrongModelSelection {
                    identity: "acme/orders".to_owned(),
                    actual_identity: "acme/other".to_owned(),
                },
                detail: "domain package selection names \"acme/orders\" but the package \
                         declares \"acme/other\""
                    .to_owned(),
            }
        );
    }

    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn two_supplied_documents_for_one_identity_refuse_as_conflicting() {
        let first = package_bytes("acme/orders", "1");
        let second = package_bytes("acme/orders", "2");
        let refusal = package_input([first.as_slice(), second.as_slice()]).unwrap_err();
        assert_eq!(refusal.code, Code::InvalidPackage);
        assert_eq!(
            refusal.cause,
            ModelRefusalCause::ConflictingPackage {
                identity: "acme/orders".to_owned()
            }
        );
        assert_eq!(refusal.cause.as_str(), "conflicting-definition");
    }

    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn a_document_that_does_not_read_refuses_with_the_readers_refusal() {
        let refusal = package_input([b"not json".as_slice()]).unwrap_err();
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        assert!(matches!(
            refusal.cause,
            ModelRefusalCause::MalformedDeclaration
                | ModelRefusalCause::IntakeMalformedDeclaration { .. }
        ));
    }

    // M5 (review of PR #200): `read_records` now runs `validate_with_semantic_ir`
    // before it walks a single node, so a document meant to exercise this
    // reader's own per-node checks below (a bare-string kind, FCD's own
    // identity form) must itself be one `agent-ix-semantic-ir`'s schema layer
    // accepts -- these helpers fill every member `semantic-ir.schema.json`
    // requires at the document, type-definition and constructs-entry levels
    // with schema-valid stand-ins, so the refusal each test asserts on is
    // this reader's own, not the validator's completeness check firing first.

    fn wire_envelope(package_identity: &str, constructs: Value, types: Value) -> Value {
        serde_json::json!({
            "contractVersion": "2.0.0",
            "canonicalization": {"algorithm": "rfc8785-v1"},
            "source": {
                "identity": format!("ix://{package_identity}/spec"),
                "version": "1.0.0",
                "dialect": "spec-bundle",
            },
            "package": {
                "identity": package_identity,
                "version": "1.0.0",
                "mappingVersions": [],
                "profileVersions": [],
            },
            "occurrences": [],
            "extensions": [],
            "constructs": constructs,
            "types": types,
        })
    }

    fn wire_construct(module: &str, name: &str, meaning: &str, members: Value) -> Value {
        serde_json::json!({
            "kind": {"module": module, "name": name},
            "moduleVersion": "1.0.0",
            "construct": {
                "identity": "none",
                "shape": "record",
                "members": members,
                "meaning": meaning,
            },
        })
    }

    /// Every member `typeDefinition` requires beyond `identity`/`kind`,
    /// filled with schema-valid stand-ins; `extra`'s own members are then
    /// merged on top.
    fn wire_type(identity: &str, kind: Value, extra: Value) -> Value {
        let mut node = serde_json::json!({
            "identity": identity,
            "displayName": identity,
            "kind": kind,
            "roles": [],
            "origin": {
                "generated": {
                    "generatorIdentity": identity,
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [identity],
                }
            },
            "constraints": [],
            "extensions": [],
            "unknownPolicy": "reject",
        });
        if let (Some(node), Some(extra)) = (node.as_object_mut(), extra.as_object()) {
            for (key, value) in extra {
                node.insert(key.clone(), value.clone());
            }
        }
        node
    }

    #[trace("TC-145", "FR-056-AC-2", "TC-1005", "FR-056-AC-33")]
    #[test]
    fn refuses_a_document_that_is_not_json() {
        let refusal = PackageDocument::parse(b"not json", fsl_foundation::IntakeLimits::default())
            .unwrap_err();
        assert_eq!(
            refusal,
            ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::IntakeMalformedDeclaration {
                    node: "$".to_owned(),
                    artifact: None,
                    span: None,
                    member: MemberPath::new(MemberRoot::Package),
                },
                detail: "package document is malformed JSON at byte 0: unexpected character"
                    .to_owned(),
            }
        );
    }

    #[trace("TC-146", "FR-056-AC-3")]
    #[test]
    fn refuses_a_bare_string_kind_as_malformed_declaration() {
        let document = wire_envelope(
            "acme/orders",
            serde_json::json!([]),
            serde_json::json!([wire_type(
                "ix://acme/orders/Count",
                serde_json::json!("scalar"),
                serde_json::json!({"scalar": "integer"}),
            )]),
        )
        .to_string();
        let refusals =
            read_records("acme/orders", &parse_document(document.as_bytes())).unwrap_err();
        assert_eq!(
            refusals,
            vec![ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::IntakeMalformedDeclaration {
                    node: "ix://acme/orders/Count".to_owned(),
                    artifact: None,
                    span: None,
                    member: MemberPath::type_definition().name("kind"),
                },
                detail: "$.types[0]: kind: a bare-string core kind is not a declared \
                          FR-208 meaning"
                    .to_owned(),
            }]
        );
    }

    #[trace("TC-897", "FR-056-AC-17")]
    #[test]
    fn admits_the_native_timestamp_alias_and_keeps_other_aliases_refused() {
        let alias = || {
            wire_type(
                "ix://acme/orders/Instant",
                serde_json::json!("alias"),
                serde_json::json!({"target": "ix://filament/native/Timestamp"}),
            )
        };
        let document = wire_envelope(
            "acme/orders",
            serde_json::json!([]),
            serde_json::json!([alias()]),
        )
        .to_string();
        assert_eq!(
            read_records("acme/orders", &parse_document(document.as_bytes()))
                .expect("FCD admits the native Timestamp alias"),
            vec![DomainPackageRecord::ScalarType(ScalarTypeRecord {
                key: declaration_key("acme/orders", "ix://acme/orders/Instant"),
                domain: ScalarValueDomain::Native(NativeValueType::Timestamp),
            })]
        );

        let mut unsupported_alias = alias();
        unsupported_alias["target"] = serde_json::json!("ix://filament/native/Integer");
        let unsupported = wire_envelope(
            "acme/orders",
            serde_json::json!([]),
            serde_json::json!([unsupported_alias]),
        )
        .to_string();
        let refusals = read_records("acme/orders", &parse_document(unsupported.as_bytes()))
            .expect_err("this reader admits only the native Timestamp alias");
        assert_eq!(refusals[0].code, Code::InvalidModelBinding);
        assert_eq!(refusals[0].cause.as_str(), "malformed-declaration");
    }

    /// Part of FR-230-AC-26 (TC-685), its reference half: a package
    /// `reference` whose `target` is the unit `ix://filament/unit/ms` names no
    /// object type, so FCD's validator refuses it and the reader reports
    /// `invalid_model_binding`/`malformed-declaration` at
    /// `TypeDefinition.target`. Not covered: the alias `Level` of a unit
    /// with `min`/`max` constraints, which waits on FCD.
    #[trace("TC-685")]
    #[test]
    fn a_reference_to_a_unit_refuses_at_its_target() {
        let reference = wire_type(
            "ix://acme/orders/Level",
            serde_json::json!("reference"),
            serde_json::json!({"target": "ix://filament/unit/ms"}),
        );
        let document = wire_envelope(
            "acme/orders",
            serde_json::json!([]),
            serde_json::json!([reference]),
        )
        .to_string();
        let refusals = read_records("acme/orders", &parse_document(document.as_bytes()))
            .expect_err("a reference to a unit is no reference");
        let [refusal] = &refusals[..] else {
            panic!("one refusal: {refusals:?}");
        };
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        assert_eq!(refusal.cause.as_str(), "malformed-declaration");
        let ModelRefusalCause::IntakeMalformedDeclaration { member, .. } = &refusal.cause else {
            panic!("a malformed declaration: {refusal:?}");
        };
        assert_eq!(*member, MemberPath::type_definition().name("target"));
    }

    /// Part of FR-230-AC-26 (TC-685), its alias half, and of FR-230-AC-16
    /// and FR-230-AC-17: an `alias` whose `target` is the unit
    /// `ix://filament/unit/ms` or `ix://filament/native/Clock` is admitted as that
    /// type under its own name. An alias of a package type, and an alias
    /// with constraints, refuse `invalid_model_binding`/`malformed-declaration`
    /// at `TypeDefinition.target` and the node. Not covered: AC-26's `min`
    /// and `max` constraints giving `Level` a domain of quantities, which
    /// filament-exact cannot hold (it has no bounded quantity value type).
    #[trace("TC-685")]
    #[test]
    fn admits_an_alias_of_a_unit_or_a_clock() {
        let alias = |name: &str, target: &str| {
            wire_type(
                &format!("ix://acme/orders/{name}"),
                serde_json::json!("alias"),
                serde_json::json!({"target": target}),
            )
        };
        let read = |types: serde_json::Value| {
            let document = wire_envelope("acme/orders", serde_json::json!([]), types).to_string();
            read_records("acme/orders", &parse_document(document.as_bytes()))
        };
        assert_eq!(
            read(serde_json::json!([
                alias("Level", "ix://filament/unit/ms"),
                alias("Stopwatch", "ix://filament/native/Clock"),
            ]))
            .expect("FCD admits a unit or clock alias"),
            vec![
                DomainPackageRecord::AliasType(AliasTypeRecord {
                    key: declaration_key("acme/orders", "ix://acme/orders/Level"),
                    target: ValueTypeRef::Unit("ms".to_owned()),
                }),
                DomainPackageRecord::AliasType(AliasTypeRecord {
                    key: declaration_key("acme/orders", "ix://acme/orders/Stopwatch"),
                    target: ValueTypeRef::Clock,
                }),
            ]
        );
        let mut bounded = alias("Level", "ix://filament/unit/ms");
        bounded["constraints"] = serde_json::json!([{
            "keyword": "max", "appliesTo": "ix://acme/orders/Level", "operands": {"value": "10"}
        }]);
        let refusals = read(serde_json::json!([bounded])).expect_err("constraints are not read");
        assert_eq!(refusals[0].code, Code::InvalidModelBinding);
        assert_eq!(refusals[0].cause.as_str(), "malformed-declaration");
        read(serde_json::json!([
            alias("Level", "ix://filament/unit/ms"),
            alias("Other", "ix://acme/orders/Level"),
        ]))
        .expect("an alias of a unit alias is read");
        let refusals = read(serde_json::json!([
            alias("Level", "ix://filament/unit/ms"),
            alias("Other", "ix://acme/orders/Missing"),
        ]))
        .expect_err("an alias of no declaration refuses");
        let ModelRefusalCause::IntakeMissingDeclaration { member, .. } = &refusals[0].cause else {
            panic!("a malformed declaration: {refusals:?}");
        };
        assert_eq!(*member, MemberPath::type_definition().name("target"));
    }

    #[trace("TC-897", "FR-056-AC-17")]
    #[test]
    fn reads_native_timestamp_alias_through_domain_package_intake() {
        let alias = wire_type(
            "ix://acme/orders/Instant",
            serde_json::json!("alias"),
            serde_json::json!({"target": "ix://filament/native/Timestamp"}),
        );
        let bytes = wire_envelope(
            "acme/orders",
            serde_json::json!([]),
            serde_json::json!([alias]),
        )
        .to_string()
        .into_bytes();
        let document = PackageDocument::parse(&bytes, IntakeLimits::default())
            .expect("the current FCD reader admits the Timestamp alias");
        let package = read_domain_package(
            DomainPackageRef {
                identity: "acme/orders".to_owned(),
            },
            &document,
        )
        .expect("the FSL domain-package reader admits the native Timestamp alias");
        let instant = declaration_key("acme/orders", "ix://acme/orders/Instant");
        assert_eq!(
            package.records,
            vec![DomainPackageRecord::ScalarType(ScalarTypeRecord {
                key: instant.clone(),
                domain: ScalarValueDomain::Native(NativeValueType::Timestamp),
            })]
        );
        let original = package
            .original(&instant)
            .expect("the alias origin is retained");
        assert_eq!(original.meaning, None);
        assert_eq!(original.member_name, None);
        assert_eq!(
            original.origin["generated"]["generatorIdentity"],
            "ix://acme/orders/Instant"
        );
    }

    /// FR-056-AC-4's second half (PR #200 review R2-3): "changing only
    /// `title` or `displayName` leaves every key, export, ordering and
    /// binding unchanged, and two artifacts with equal titles stay distinct
    /// declarations." FCD's own wire carries `displayName` (not a separate
    /// `title`); this reader's `identity`-only key derivation never reads
    /// it, so both halves hold by construction -- this test is the actual
    /// Test verification the row claims, not just the argument for it.
    #[trace("TC-145", "FR-056-AC-4")]
    #[test]
    fn changing_only_displayname_leaves_records_unchanged_and_equal_titles_stay_distinct() {
        let one_type = |identity: &str, display_name: &str| {
            let mut node = wire_type(
                identity,
                serde_json::json!({"module": "acme/orders", "name": "order"}),
                serde_json::json!({"supertypes": [], "fields": [], "operations": []}),
            );
            node["displayName"] = serde_json::json!(display_name);
            node
        };
        let document_of = |types: Value| {
            wire_envelope(
                "acme/orders",
                serde_json::json!([wire_construct(
                    "acme/orders",
                    "order",
                    meaning::OBJECT_TYPE,
                    serde_json::json!({}),
                )]),
                types,
            )
            .to_string()
            .into_bytes()
        };

        // Half one: changing only displayName changes nothing else.
        let titled_a = document_of(serde_json::json!([one_type(
            "ix://acme/orders/Order",
            "Order A"
        )]));
        let titled_b = document_of(serde_json::json!([one_type(
            "ix://acme/orders/Order",
            "A Totally Different Title"
        )]));
        let records_a = read_records("acme/orders", &parse_document(&titled_a))
            .expect("displayName alone never refuses");
        let records_b = read_records("acme/orders", &parse_document(&titled_b))
            .expect("displayName alone never refuses");
        assert_eq!(
            records_a, records_b,
            "changing only displayName must not change the resulting records"
        );

        // Half two: two artifacts sharing one title stay distinct declarations.
        let shared_title = document_of(serde_json::json!([
            one_type("ix://acme/orders/Order", "Shared Title"),
            one_type("ix://acme/orders/Invoice", "Shared Title"),
        ]));
        let records = read_records("acme/orders", &parse_document(&shared_title))
            .expect("two artifacts with equal titles are still two distinct declarations");
        assert_eq!(records.len(), 2, "both equal-titled artifacts are admitted");
        let keys: std::collections::BTreeSet<_> =
            records.iter().map(DomainPackageRecord::key).collect();
        assert_eq!(
            keys.len(),
            2,
            "equal titles must not collapse two distinct artifacts onto one key"
        );
    }

    #[trace("TC-145", "FR-056-AC-4")]
    #[test]
    fn refuses_fcd_own_identity_form_as_malformed_declaration() {
        let document = wire_envelope(
            "acme/orders",
            serde_json::json!([wire_construct(
                "acme/orders",
                "order",
                meaning::OBJECT_TYPE,
                serde_json::json!({}),
            )]),
            serde_json::json!([wire_type(
                "ix://acme/orders/type/Order",
                serde_json::json!({"module": "acme/orders", "name": "order"}),
                serde_json::json!({"supertypes": [], "fields": [], "operations": []}),
            )]),
        )
        .to_string();
        let refusals =
            read_records("acme/orders", &parse_document(document.as_bytes())).unwrap_err();
        assert_eq!(
            refusals,
            vec![ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::IntakeMalformedDeclaration {
                    node: "ix://acme/orders/type/Order".to_owned(),
                    artifact: None,
                    span: None,
                    member: MemberPath::type_definition().name("identity"),
                },
                detail: "$.types[0]: identity: \"ix://acme/orders/type/Order\" is not \
                          ix://acme/orders/<artifact id>"
                    .to_owned(),
            }]
        );
    }

    /// M5: an `abstract` present but not a boolean is exactly the shape
    /// `expect_bool` in `agent-ix-semantic-ir`'s own schema layer refuses
    /// (`crates/semantic-ir/src/schema.rs`'s `type_definition`), so this
    /// document never reaches `read_type_node`'s own hand-rolled `abstract`
    /// check at all -- `validate_with_semantic_ir` refuses it first, naming
    /// the validator's own diagnostic (its owning declaration, code and
    /// message).
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_non_boolean_abstract_via_the_semantic_ir_validator() {
        let document = wire_envelope(
            "acme/orders",
            serde_json::json!([wire_construct(
                "acme/orders",
                "order",
                meaning::OBJECT_TYPE,
                serde_json::json!({}),
            )]),
            serde_json::json!([wire_type(
                "ix://acme/orders/Order",
                serde_json::json!({"module": "acme/orders", "name": "order"}),
                serde_json::json!({
                    "supertypes": [],
                    "fields": [],
                    "operations": [],
                    "abstract": "yes",
                }),
            )]),
        )
        .to_string();
        let refusals =
            read_records("acme/orders", &parse_document(document.as_bytes())).unwrap_err();
        // `Located::owner` (PR #200 review R2-2): the cause names the nearest
        // declaration owning `/ir/types/0/abstract`, not the raw pointer
        // (FR-056-AC-2: every reader diagnostic keeps its IR node). The
        // validator's code and input path (FR-056, "Every diagnostic retains
        // the actual input path") have no typed field, so they are checked in
        // the detail.
        assert_eq!(refusals.len(), 1);
        assert_eq!(refusals[0].code, Code::InvalidModelBinding);
        assert_eq!(
            refusals[0].cause,
            ModelRefusalCause::IntakeMalformedDeclaration {
                node: "ix://acme/orders/Order".to_owned(),
                artifact: None,
                span: None,
                member: MemberPath::type_definition().name("abstract"),
            }
        );
        assert!(
            refusals[0].detail.contains("/ir/types/0/abstract")
                && refusals[0]
                    .detail
                    .contains("agent-ix.semantic-ir.SCHEMA_VIOLATION"),
            "{refusals:?}"
        );
    }

    /// R2-2 (PR #200 review round 2): `validate_with_semantic_ir` used to
    /// build one refusal from the *first* `Severity::Error` diagnostic and
    /// silently drop every later one -- FR-056-AC-2 requires retaining
    /// "every reader diagnostic". Two schema-invalid types, each with its
    /// own non-boolean `abstract`, must both be named.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_every_semantic_ir_diagnostic_not_only_the_first() {
        let document = wire_envelope(
            "acme/orders",
            serde_json::json!([wire_construct(
                "acme/orders",
                "order",
                meaning::OBJECT_TYPE,
                serde_json::json!({}),
            )]),
            serde_json::json!([
                wire_type(
                    "ix://acme/orders/Order",
                    serde_json::json!({"module": "acme/orders", "name": "order"}),
                    serde_json::json!({
                        "supertypes": [],
                        "fields": [],
                        "operations": [],
                        "abstract": "yes",
                    }),
                ),
                wire_type(
                    "ix://acme/orders/Invoice",
                    serde_json::json!({"module": "acme/orders", "name": "order"}),
                    serde_json::json!({
                        "supertypes": [],
                        "fields": [],
                        "operations": [],
                        "abstract": "also yes",
                    }),
                ),
            ]),
        )
        .to_string();
        let refusals =
            read_records("acme/orders", &parse_document(document.as_bytes())).unwrap_err();
        assert_eq!(
            refusals.len(),
            2,
            "both invalid types refuse, not only the first"
        );
        let domain_refusals = read_domain_package(
            DomainPackageRef {
                identity: "acme/orders".to_owned(),
            },
            &parse_document(document.as_bytes()),
        )
        .expect_err("a reader-refused document never enters FSL declaration intake");
        assert_eq!(
            domain_refusals, refusals,
            "every shared diagnostic keeps its reader order at domain intake"
        );
        let nodes: std::collections::BTreeSet<&str> = refusals
            .iter()
            .map(|refusal| match &refusal.cause {
                ModelRefusalCause::IntakeMalformedDeclaration { node, .. } => node.as_str(),
                other => panic!("expected IntakeMalformedDeclaration, got {other:?}"),
            })
            .collect();
        assert_eq!(
            nodes,
            std::collections::BTreeSet::from([
                "ix://acme/orders/Order",
                "ix://acme/orders/Invoice"
            ]),
            "each diagnostic names its own owning declaration, not just the first one's"
        );
    }

    /// Every member `semantic-ir.schema.json`'s `field` requires beyond
    /// `identity`/`typeRef`, filled with schema-valid stand-ins.
    fn wire_field(identity: &str, name: &str, type_ref: &str) -> Value {
        serde_json::json!({
            "identity": identity,
            "name": name,
            "typeRef": type_ref,
            "presence": "optional",
            "nullable": false,
            "defaultKind": "none",
            // `crate::model::intake::NodeCtx::multiplicity` requires
            // `ordered`/`unique` present on every field multiplicity it
            // reads, but `agent-ix-semantic-ir`'s own `field_rules` refuses
            // either key present at all on a single-valued one (`upper <=
            // 1`, `FLAGS_ON_NON_COLLECTION`) -- an unbounded multiplicity
            // satisfies both.
            "multiplicity": {"lower": 0, "ordered": false, "unique": true},
            "origin": {
                "generated": {
                    "generatorIdentity": identity,
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [identity],
                }
            },
        })
    }

    /// A one-type, one-field document, wrapping `field`'s `typeRef` in
    /// `field`.
    fn document_with_one_field(field: Value) -> Vec<u8> {
        wire_envelope(
            "acme/orders",
            serde_json::json!([wire_construct(
                "acme/orders",
                "order",
                meaning::OBJECT_TYPE,
                serde_json::json!({}),
            )]),
            serde_json::json!([
                wire_type(
                    "ix://acme/orders/Widget",
                    serde_json::json!({"module": "acme/orders", "name": "order"}),
                    serde_json::json!({
                        "supertypes": [],
                        "fields": [field],
                        "operations": [],
                    }),
                ),
                // A real node of the package, for a `typeRef` naming a
                // package type -- `agent-ix-semantic-ir`'s own
                // `UNRESOLVED_TYPE_REF` rule requires the reference to
                // resolve to a declared identity, same as FSL's own
                // `read_value_type_ref`.
                wire_type(
                    "ix://acme/orders/OtherType",
                    serde_json::json!({"module": "acme/orders", "name": "order"}),
                    serde_json::json!({"supertypes": [], "fields": [], "operations": []}),
                ),
            ]),
        )
        .to_string()
        .into_bytes()
    }

    #[trace("TC-145", "FR-056-AC-4", "FR-056-AC-44")]
    #[test]
    fn admits_hyphenated_artifact_ids_and_preserves_underscored_member_names() {
        let types = serde_json::json!([
            wire_type(
                "ix://acme/orders/sys-pump",
                serde_json::json!({"module": "acme/orders", "name": "entity"}),
                serde_json::json!({
                    "supertypes": [],
                    "fields": [wire_field(
                        "ix://acme/orders/sys-pump/created_at",
                        "created_at",
                        "ix://filament/native/Boolean",
                    )],
                    "operations": [],
                }),
            ),
            wire_type(
                "ix://acme/orders/FR-001",
                serde_json::json!({"module": "acme/orders", "name": "entity"}),
                serde_json::json!({"supertypes": [], "fields": [], "operations": []}),
            ),
            wire_type(
                "ix://acme/orders/OP-001",
                serde_json::json!({"module": "acme/orders", "name": "entity"}),
                serde_json::json!({
                    "supertypes": [],
                    "fields": [wire_field(
                        "ix://acme/orders/OP-001/owner_ref",
                        "owner_ref",
                        "ix://acme/orders/FR-001",
                    )],
                    "operations": [{
                        "identity": "ix://acme/orders/OP-001/find_by_id",
                        "name": "find_by_id",
                        "params": [wire_field(
                            "ix://acme/orders/OP-001/find_by_id/created_at",
                            "created_at",
                            "ix://acme/orders/FR-001",
                        )],
                        "pre": [],
                        "post": [],
                        "origin": {
                            "generated": {
                                "generatorIdentity": "ix://acme/orders/OP-001/find_by_id",
                                "generatorVersion": "1.0.0",
                                "inputIdentities": ["ix://acme/orders/OP-001/find_by_id"],
                            }
                        },
                    }],
                }),
            ),
        ]);
        let bytes = wire_envelope(
            "acme/orders",
            serde_json::json!([wire_construct(
                "acme/orders",
                "entity",
                meaning::OBJECT_TYPE,
                serde_json::json!({}),
            )]),
            types,
        )
        .to_string()
        .into_bytes();

        let records = read_records("acme/orders", &parse_document(&bytes))
            .expect("FR-154 admits the hyphenated artifact IDs and resolves their references");
        let keys: std::collections::BTreeSet<_> = records
            .iter()
            .map(|record| record.key().node.as_str())
            .collect();
        assert!(keys.contains("ix://acme/orders/sys-pump"));
        assert!(keys.contains("ix://acme/orders/sys-pump/created_at"));
        assert!(keys.contains("ix://acme/orders/FR-001"));
        assert!(keys.contains("ix://acme/orders/OP-001"));
        assert!(keys.contains("ix://acme/orders/OP-001/owner_ref"));
        assert!(keys.contains("ix://acme/orders/OP-001/find_by_id"));

        let owner_ref = records
            .iter()
            .find_map(|record| match record {
                DomainPackageRecord::FieldMember(field)
                    if field.key.node == "ix://acme/orders/OP-001/owner_ref" =>
                {
                    Some(field)
                }
                _ => None,
            })
            .expect("the OP-001 field is retained under its authored member name");
        assert_eq!(
            owner_ref.value_type,
            ValueTypeRef::Package(DeclarationKey {
                package: "acme/orders".to_owned(),
                node: "ix://acme/orders/FR-001".to_owned(),
            }),
            "owner_ref resolves to the hyphenated FR-001 declaration"
        );

        let find_by_id = records
            .iter()
            .find_map(|record| match record {
                DomainPackageRecord::OperationMember(operation)
                    if operation.key.node == "ix://acme/orders/OP-001/find_by_id" =>
                {
                    Some(operation)
                }
                _ => None,
            })
            .expect("the OP-001 operation is retained under its authored name");
        assert_eq!(
            find_by_id.parameters[0].key.node, "ix://acme/orders/OP-001/find_by_id/created_at",
            "the operation parameter identity keeps its authored underscore name"
        );
    }

    #[trace("TC-145", "FR-056-AC-4")]
    #[test]
    fn hyphens_are_allowed_in_artifact_ids_but_not_member_names() {
        assert_eq!(
            type_identity_segment("acme/orders", "ix://acme/orders/sys-pump"),
            Some("sys-pump"),
        );
        assert_eq!(
            type_identity_segment("acme/orders", "ix://acme/orders/-sys_pump"),
            None,
        );
        assert_eq!(
            member_identity_name(
                "ix://acme/orders/sys-pump",
                "ix://acme/orders/sys-pump/created_at",
            ),
            Some("created_at"),
        );
        assert_eq!(
            member_identity_name(
                "ix://acme/orders/sys-pump",
                "ix://acme/orders/sys-pump/created-at",
            ),
            None,
        );
    }

    /// A field whose multiplicity `upper` is 2^60 + 1, a whole number no
    /// double equals, is refused at the parse `noncanonical_wire` at that
    /// bound's pointer. Admission returns that refusal before check 3
    /// (FR-056, IR FR-038-AC-93): the bound is never read as its double,
    /// 2^60, and the document never admits.
    #[trace("TC-145", "FR-056-AC-13")]
    #[test]
    fn a_u64_bound_above_2_53_refuses_at_its_pointer() {
        const EXACT: u64 = (1 << 60) + 1;
        let mut field = wire_field(
            "ix://acme/orders/Widget/count",
            "count",
            "ix://filament/native/Integer",
        );
        field["multiplicity"] =
            serde_json::json!({"lower": 0, "upper": EXACT, "ordered": false, "unique": true});
        let bytes = document_with_one_field(field);
        let expected = noncanonical_number(
            "/types/0/fields/0/multiplicity/upper".parse().unwrap(),
            Inexact::Integer,
            &EXACT.to_string(),
        );
        assert_eq!(
            PackageDocument::parse(&bytes, fsl_foundation::IntakeLimits::default()).unwrap_err(),
            expected
        );
    }

    // `agent-ix-semantic-ir` at the pinned rev resolves
    // `ix://filament/native/<Name>` at the validator layer (see
    // `validate_with_semantic_ir`'s own doc comment for FCD's upstream fix
    // and why it still does not widen what this reader accepts), and
    // end-to-end native-typeRef resolution is exercised via
    // `tests/model_intake.rs`'s
    // `reading_fcd_199s_golden_shape_reads_all_12_types`.
    // These tests instead drive [`read_value_type_ref`] directly, the same
    // resolver every field/parameter/`returns` typeRef site calls, so each
    // one's own refusal/success shape is pinned independently of any one
    // fixture document.

    /// PR #200 review R2-4/R3-3: untagged, not re-traced. This drives
    /// [`read_value_type_ref`] directly -- a native `typeRef`'s own
    /// resolution rule, no FR-056 AC's subject (AC-1 covers per-IR-node
    /// declaration production: meaning, exports, artifact id, span). FR-152
    /// (`filament-specification`) does carry acceptance criteria for the
    /// systems binder's own reference resolution (FR-152-AC-1..8), but no
    /// `FR-151-AC` or `FR-152-AC` criterion exists anywhere in this repo's
    /// own spec -- tagging a test with one would point at a criterion that
    /// does not exist locally.
    /// FR-152-AC-4 in particular ("port direction, port interface type and
    /// multiplicity are all enforced before a connection is exposed",
    /// verified by TC-197) is about the binder's own `check_connection`
    /// (`crate::model::systems`), not about intake's wire-level `typeRef`
    /// reading this test exercises. Untagged rather than mistagged, the
    /// same honest-untag choice as `xtask/src/cargo_pin.rs`'s tests (F6).
    #[test]
    fn resolves_a_known_native_type_ref() {
        let node = serde_json::json!({"identity": "ix://acme/orders/Widget/flag"});
        let ctx = NodeCtx::new(&node, "$.types[0].fields[0]");
        let value_type =
            read_value_type_ref("acme/orders", &ctx, "ix://filament/native/Boolean", false)
                .expect("a known, unparameterized native typeRef resolves");
        assert_eq!(value_type, ValueTypeRef::Native(NativeValueType::Boolean));
    }

    #[test]
    fn resolves_clock_only_for_a_clock_field() {
        let node = serde_json::json!({"identity": "ix://acme/orders/Widget/clock"});
        let ctx = NodeCtx::new(&node, "$.types[0].fields[0]");
        assert_eq!(
            read_value_type_ref("acme/orders", &ctx, "ix://filament/native/Clock", true)
                .expect("Clock is admitted as a field place"),
            ValueTypeRef::Clock
        );
        assert!(
            read_value_type_ref("acme/orders", &ctx, "ix://filament/native/Clock", false).is_err()
        );
    }

    #[trace("TC-897", "FR-056-AC-17")]
    #[test]
    fn resolves_timestamp_as_a_distinct_native_type_ref() {
        let node = serde_json::json!({"identity": "ix://acme/orders/Widget/instant"});
        let ctx = NodeCtx::new(&node, "$.types[0].fields[0]");
        let value_type =
            read_value_type_ref("acme/orders", &ctx, "ix://filament/native/Timestamp", false)
                .expect("Timestamp is a native value type");
        assert_eq!(value_type, ValueTypeRef::Native(NativeValueType::Timestamp));
        assert_eq!(value_type.to_string(), "ix://filament/native/Timestamp");
    }

    /// PR #200 review R2-4/R3-3: untagged, not re-traced -- see
    /// `resolves_a_known_native_type_ref`'s own doc comment (no local
    /// FR-151-AC/FR-152-AC row exists to tag against, and FR-152-AC-4 is
    /// the binder's `check_connection`, not intake's typeRef reading).
    /// Also a direct `read_value_type_ref` test, not AC-3's kind/meaning
    /// subject.
    #[test]
    fn refuses_an_unknown_native_type_ref_as_malformed_declaration() {
        let node = serde_json::json!({"identity": "ix://acme/orders/Widget/flag"});
        let ctx = NodeCtx::new(&node, "$.types[0].fields[0]");
        let refusal = read_value_type_ref(
            "acme/orders",
            &ctx,
            "ix://filament/native/Frobnicate",
            false,
        )
        .expect_err("a native-prefixed typeRef naming no native value type refuses");
        assert_eq!(
            refusal,
            ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::IntakeMalformedDeclaration {
                    node: "ix://acme/orders/Widget/flag".to_owned(),
                    artifact: None,
                    span: None,
                    member: MemberPath::type_definition()
                        .name("fields")
                        .index(0)
                        .name("typeRef"),
                },
                detail: "$.types[0].fields[0]: typeRef: \"ix://filament/native/Frobnicate\" \
                          names no native value type FSL declares"
                    .to_owned(),
            }
        );
    }

    /// `ix://filament/native/UUID`, the typeRef FCD emits for fields such as
    /// `Pump.id`, resolves to FSL's native `Uuid` value type.
    ///
    /// PR #200 review R2-4/R3-3: untagged, not re-traced -- see
    /// `resolves_a_known_native_type_ref`'s own doc comment (no local
    /// FR-151-AC/FR-152-AC row exists to tag against, and FR-152-AC-4 is
    /// the binder's `check_connection`, not intake's typeRef reading).
    /// Also a direct `read_value_type_ref` test, not AC-3's kind/meaning
    /// subject.
    #[test]
    fn resolves_uuid_as_a_native_value_type() {
        let node = serde_json::json!({"identity": "ix://agent-ix/architecture/Pump/id"});
        let ctx = NodeCtx::new(&node, "$.types[0].fields[0]");
        let resolved = read_value_type_ref(
            "agent-ix/architecture",
            &ctx,
            "ix://filament/native/UUID",
            false,
        )
        .expect("UUID is a native value type");
        assert_eq!(resolved, ValueTypeRef::Native(NativeValueType::Uuid));
    }

    /// FR-056-AC-43, FR-505-AC-6 (TC-897 step 3, TC-1300): a bare
    /// `ix://filament/native/Text`, `Rational` or `Decimal` `typeRef` resolves to
    /// the native name, declaring no node: the member has no checked type and
    /// is refused where used. Read below the semantic-IR validator, whose
    /// pinned native set names no `Rational`, so this is the Rational case's
    /// only intake-level assertion until the validator carries it.
    #[trace("TC-897")]
    #[test]
    fn admits_a_bare_native_text_rational_or_decimal_with_no_checked_type() {
        let node = serde_json::json!({"identity": "ix://acme/orders/Widget/amount"});
        let ctx = NodeCtx::new(&node, "$.types[0].fields[0]");
        for (name, native) in [
            ("Text", NativeValueType::Text),
            ("Rational", NativeValueType::Rational),
            ("Decimal", NativeValueType::Decimal),
        ] {
            let resolved = read_value_type_ref(
                "acme/orders",
                &ctx,
                &format!("ix://filament/native/{name}"),
                false,
            )
            .unwrap_or_else(|refusal| panic!("{name} resolves: {refusal:?}"));
            assert_eq!(resolved, ValueTypeRef::Native(native), "{name}");
        }
        let unknown = read_value_type_ref(
            "acme/orders",
            &ctx,
            "ix://filament/native/UnknownText",
            false,
        )
        .expect_err("an undeclared native name refuses");
        assert_eq!(unknown.code, Code::InvalidModelBinding);
    }

    // `read_records`'s own two hand-rolled `unsupported_at` refusals -- a
    // non-empty operation `frame` and a non-empty type-level
    // `relationships[]` -- and its known-but-unsupported-FR-208-meaning
    // refusal are branches that survive `validate_with_semantic_ir`'s gate:
    // FCD's own schema and `constructs.rs` rules permit all three shapes
    // generically (`frame`, `relationships` and an FR-208 `meaning` string
    // are all optional, free-form members from FCD's point of view), so a
    // document reaching them is schema-valid and these are genuinely this
    // reader's own narrower-than-FCD refusals, not the validator's.

    /// A two-type document -- `Widget` (the node under test) and
    /// `OtherType` (a real node of the package for a `target`/`creates`
    /// reference to resolve against, since `agent-ix-semantic-ir`'s own
    /// `constructs.rs` rules -- `frames`'s `UNRESOLVED_FRAME_PATH`, a
    /// relationship's own reference checks -- require these to name a real
    /// declared node) -- with `extra` merged onto `Widget`'s own members,
    /// on top of the `fields`/`operations`/`supertypes` every `OBJECT_TYPE`
    /// needs present for `read_object_type` to run at all.
    fn document_with_object_type_extra(extra: Value) -> Vec<u8> {
        let mut widget = serde_json::json!({
            "supertypes": [],
            "fields": [],
            "operations": [],
        });
        if let (Some(widget_obj), Some(extra_obj)) = (widget.as_object_mut(), extra.as_object()) {
            for (key, value) in extra_obj {
                widget_obj.insert(key.clone(), value.clone());
            }
        }
        wire_envelope(
            "acme/orders",
            serde_json::json!([wire_construct(
                "acme/orders",
                "order",
                meaning::OBJECT_TYPE,
                serde_json::json!({}),
            )]),
            serde_json::json!([
                wire_type(
                    "ix://acme/orders/Widget",
                    serde_json::json!({"module": "acme/orders", "name": "order"}),
                    widget,
                ),
                wire_type(
                    "ix://acme/orders/OtherType",
                    serde_json::json!({"module": "acme/orders", "name": "order"}),
                    serde_json::json!({"supertypes": [], "fields": [], "operations": []}),
                ),
            ]),
        )
        .to_string()
        .into_bytes()
    }

    /// FR-103: an operation `frame` that actually declares
    /// something -- here a `creates` naming a real object type of the
    /// document -- resolves to an `OperationEffect` naming that type's own
    /// key, instead of refusing as unsupported (superseding this test's own
    /// prior FR-056-AC-3 assertion, from before FR-103 amended it).
    #[trace("TC-146", "FR-103-AC-1")]
    #[test]
    fn a_non_empty_operation_frame_resolves_to_its_effect() {
        let document = document_with_object_type_extra(serde_json::json!({
            "operations": [{
                "identity": "ix://acme/orders/Widget/discard",
                "name": "discard",
                "params": [],
                "pre": [],
                "post": [],
                "origin": {
                    "generated": {
                        "generatorIdentity": "ix://acme/orders/Widget/discard",
                        "generatorVersion": "1.0.0",
                        "inputIdentities": ["ix://acme/orders/Widget/discard"],
                    }
                },
                "frame": {
                    "modifies": [],
                    "creates": ["ix://acme/orders/OtherType"],
                    "deletes": [],
                },
            }],
        }));
        let records = read_records("acme/orders", &parse_document(&document))
            .expect("a creates entry naming a real object type is admitted");
        let operation = records
            .iter()
            .find_map(|record| match record {
                DomainPackageRecord::OperationMember(operation) => Some(operation),
                _ => None,
            })
            .expect("the operation is read");
        assert_eq!(
            operation.effect,
            OperationEffect {
                modifies: Vec::new(),
                creates: vec![DeclarationKey {
                    package: "acme/orders".to_owned(),
                    node: "ix://acme/orders/OtherType".to_owned(),
                }],
                deletes: Vec::new(),
                ..Default::default()
            }
        );
    }

    /// A type's own non-empty inline `relationships[]`, in the real
    /// `sourceEnd`/`targetEnd` shape FCD #199/#200 gap 3 fixes (`role` is
    /// required on `sourceEnd`, optional on `targetEnd` --
    /// `agent-ix-semantic-ir`'s own `relationshipSourceEnd`/
    /// `relationshipTargetEnd` schemas -- so both are exercised here), is
    /// read into a [`RelationshipRecord`], not refused.
    ///
    /// This calls [`read_object_type`] directly rather than through
    /// [`read_records`]: at this crate's now-pinned `agent-ix-semantic-ir`
    /// rev the schema for this shape admits `sourceEnd`/`targetEnd`, so the
    /// full pipeline would work too (confirmed by
    /// `reading_fcd_199s_golden_shape_reads_all_12_types`
    /// in `tests/model_intake.rs`, whose `Flow2` type reads clean this same
    /// way); this unit test still drives `read_object_type` directly so its
    /// own hand-rolled `sourceEnd`/`targetEnd` shape is pinned independently
    /// of any one fixture document. Same reason
    /// [`resolves_a_known_native_type_ref`] drives `read_value_type_ref`
    /// directly instead of through the full pipeline.
    #[trace("TC-145", "FR-056-AC-5")]
    #[test]
    fn reads_an_inline_relationship_with_the_real_source_end_and_target_end_shape() {
        let type_value = serde_json::json!({
            "identity": "ix://acme/orders/Flow2",
            "supertypes": ["ix://acme/orders/Flow"],
            "fields": [],
            "operations": [],
            "featureOrder": [],
            "relationships": [{
                "identity": "ix://acme/orders/relationship/Flow2-specializes-Flow",
                "category": "structural",
                "composite": false,
                "direction": "source-to-target",
                "origin": {"source": {"sourceIdentity": "ix://acme/orders/spec", "startLine": 1, "startColumn": 1}},
                "sourceEnd": {
                    "role": "specializes",
                    "type": "ix://acme/orders/Flow2",
                    "multiplicity": {"lower": 0, "ordered": false, "unique": false},
                },
                "targetEnd": {
                    "type": "ix://acme/orders/Flow",
                    "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
                },
            }],
        });
        let mut records = Vec::new();
        read_object_type(
            "acme/orders",
            &type_value,
            "ix://acme/orders/Flow2",
            "$.types[0]",
            ObjectShape::Interface,
            &mut records,
            &mut Vec::new(),
        )
        .expect("the real sourceEnd/targetEnd relationship shape reads, it is not refused");

        let relationship = records
            .iter()
            .find_map(|record| match record {
                DomainPackageRecord::Relationship(relationship) => Some(relationship),
                _ => None,
            })
            .expect("read_object_type appends one Relationship record per declared relationship");

        assert_eq!(
            relationship.key,
            declaration_key(
                "acme/orders",
                "ix://acme/orders/relationship/Flow2-specializes-Flow",
            )
        );
        assert_eq!(
            relationship.direction,
            RelationshipDirection::SourceToTarget
        );
        assert_eq!(relationship.source.role.as_deref(), Some("specializes"));
        assert_eq!(
            relationship.source.type_identity,
            declaration_key("acme/orders", "ix://acme/orders/Flow2")
        );
        assert_eq!(
            relationship.source.multiplicity.map(|m| m.upper),
            Some(None)
        );
        // `targetEnd.role` is absent here: `relationshipTargetEnd`'s own
        // schema does not require it, and this reader preserves that as
        // `None`, not a fabricated default.
        assert_eq!(relationship.target.role, None);
        assert_eq!(
            relationship.target.type_identity,
            declaration_key("acme/orders", "ix://acme/orders/Flow")
        );
        assert_eq!(
            relationship.target.multiplicity.map(|m| m.upper),
            Some(Some(1))
        );
    }

    /// `direction` on this shape is source-to-target/target-to-source/
    /// bidirectional/undirected -- the full vocabulary
    /// [`RelationshipDirection`] already carries for [`read_connection`]'s
    /// `flowDirection` (which never admits `undirected`) -- so `undirected`
    /// is exercised here specifically, on this shape's own `direction`
    /// member, never `flowDirection`.
    #[trace("TC-145", "FR-056-AC-5")]
    #[test]
    fn reads_an_undirected_inline_relationship() {
        let type_value = serde_json::json!({
            "identity": "ix://acme/orders/Widget",
            "supertypes": [],
            "fields": [],
            "operations": [],
            "relationships": [{
                "identity": "ix://acme/orders/relationship/Widget-peer-Widget",
                "category": "structural",
                "composite": false,
                "direction": "undirected",
                "origin": {"source": {"sourceIdentity": "ix://acme/orders/spec", "startLine": 1, "startColumn": 1}},
                "sourceEnd": {
                    "role": "peer",
                    "type": "ix://acme/orders/Widget",
                    "multiplicity": {"lower": 0, "ordered": false, "unique": false},
                },
                "targetEnd": {
                    "role": "peer",
                    "type": "ix://acme/orders/Widget",
                    "multiplicity": {"lower": 0, "ordered": false, "unique": false},
                },
            }],
        });
        let mut records = Vec::new();
        read_object_type(
            "acme/orders",
            &type_value,
            "ix://acme/orders/Widget",
            "$.types[0]",
            ObjectShape::Object,
            &mut records,
            &mut Vec::new(),
        )
        .expect("undirected is a real member of RelationshipDirection, not refused");

        let relationship = records
            .iter()
            .find_map(|record| match record {
                DomainPackageRecord::Relationship(relationship) => Some(relationship),
                _ => None,
            })
            .expect("read_object_type appends one Relationship record per declared relationship");
        assert_eq!(relationship.direction, RelationshipDirection::Undirected);
    }

    /// The published Semantic IR identity form for a relationship member is
    /// `ix://<pkg>/relationship/<Owner>-<verb>-<Other>`, distinct from the
    /// owner/name form used by fields and operations.
    #[trace("TC-145", "FR-056-AC-5")]
    #[test]
    fn reads_a_relationship_member_with_the_canonical_identity_form() {
        let type_value = serde_json::json!({
            "identity": "ix://acme/orders/Flow2",
            "supertypes": [],
            "fields": [],
            "operations": [],
            "relationships": [{
                "identity": "ix://acme/orders/relationship/Flow2-specializes-Flow",
                "category": "structural",
                "composite": false,
                "direction": "source-to-target",
                "origin": {"source": {"sourceIdentity": "ix://acme/orders/spec", "startLine": 1, "startColumn": 1}},
                "sourceEnd": {
                    "role": "specializes",
                    "type": "ix://acme/orders/Flow2",
                    "multiplicity": {"lower": 0, "ordered": false, "unique": false},
                },
                "targetEnd": {
                    "type": "ix://acme/orders/Flow",
                    "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
                },
            }],
        });
        let mut records = Vec::new();
        read_object_type(
            "acme/orders",
            &type_value,
            "ix://acme/orders/Flow2",
            "$.types[0]",
            ObjectShape::Object,
            &mut records,
            &mut Vec::new(),
        )
        .expect("the canonical relationship identity is admitted");
        let relationship = records
            .iter()
            .find_map(|record| match record {
                DomainPackageRecord::Relationship(relationship) => Some(relationship),
                _ => None,
            })
            .expect("the relationship is appended to the record list");
        assert_eq!(
            relationship.key,
            declaration_key(
                "acme/orders",
                "ix://acme/orders/relationship/Flow2-specializes-Flow"
            )
        );
    }

    /// FR-154's owner/name member identity remains valid for fields and
    /// operations, but a relationship uses the package-rooted relationship
    /// slot and refuses an owner/name identity.
    #[trace("TC-145", "FR-056-AC-5")]
    #[test]
    fn refuses_a_relationship_member_with_an_owner_name_identity() {
        let type_value = serde_json::json!({
            "identity": "ix://acme/orders/Flow2",
            "supertypes": [],
            "fields": [],
            "operations": [],
            "relationships": [{
                "identity": "ix://acme/orders/Flow2/specializes",
                "category": "structural",
                "composite": false,
                "direction": "source-to-target",
                "origin": {"source": {"sourceIdentity": "ix://acme/orders/spec", "startLine": 1, "startColumn": 1}},
                "sourceEnd": {
                    "role": "specializes",
                    "type": "ix://acme/orders/Flow2",
                    "multiplicity": {"lower": 0, "ordered": false, "unique": false},
                },
                "targetEnd": {
                    "type": "ix://acme/orders/Flow",
                    "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
                },
            }],
        });
        let mut records = Vec::new();
        let refusal = read_object_type(
            "acme/orders",
            &type_value,
            "ix://acme/orders/Flow2",
            "$.types[0]",
            ObjectShape::Object,
            &mut records,
            &mut Vec::new(),
        )
        .expect_err("owner/name is not the relationship slot identity");
        assert!(
            refusal
                .detail
                .contains("is not ix://acme/orders/relationship/<Name>-<verb>-<TargetName>"),
            "{}",
            refusal.detail
        );
    }

    /// H1 (PR #200 review), FR-056-AC-5's other half: "a relationship
    /// member with no ... source span refuses `malformed-declaration`".
    #[trace("TC-145", "FR-056-AC-5")]
    #[test]
    fn refuses_a_relationship_member_with_no_source_span() {
        let type_value = serde_json::json!({
            "identity": "ix://acme/orders/Flow2",
            "supertypes": [],
            "fields": [],
            "operations": [],
            "relationships": [{
                "identity": "ix://acme/orders/relationship/Flow2-specializes-Flow",
                "category": "structural",
                "composite": false,
                "direction": "source-to-target",
                "sourceEnd": {
                    "role": "specializes",
                    "type": "ix://acme/orders/Flow2",
                    "multiplicity": {"lower": 0, "ordered": false, "unique": false},
                },
                "targetEnd": {
                    "type": "ix://acme/orders/Flow",
                    "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
                },
            }],
        });
        let mut records = Vec::new();
        let refusal = read_object_type(
            "acme/orders",
            &type_value,
            "ix://acme/orders/Flow2",
            "$.types[0]",
            ObjectShape::Object,
            &mut records,
            &mut Vec::new(),
        )
        .expect_err("a relationship member with no origin.source refuses per FR-056-AC-5");
        assert!(
            refusal.detail.contains("origin.source: missing"),
            "{}",
            refusal.detail
        );
    }

    /// R2-5 (PR #200 review round 2): `read_relationship`'s own `direction`
    /// match is the fourth panic-to-refusal conversion H3 made (the review's
    /// brief named three -- `read_endpoint`'s `direction`, `read_connection`'s
    /// `flowDirection`, `read_population`'s `extent` -- but this fourth one
    /// changed too, and had no regression test of its own).
    #[test]
    fn refuses_an_unrecognized_relationship_direction_instead_of_panicking() {
        let type_value = serde_json::json!({
            "identity": "ix://acme/orders/Flow2",
            "supertypes": [],
            "fields": [],
            "operations": [],
            "relationships": [{
                "identity": "ix://acme/orders/relationship/Flow2-specializes-Flow",
                "category": "structural",
                "composite": false,
                "direction": "sideways",
                "origin": {"source": {"sourceIdentity": "ix://acme/orders/spec", "startLine": 1, "startColumn": 1}},
                "sourceEnd": {
                    "role": "specializes",
                    "type": "ix://acme/orders/Flow2",
                    "multiplicity": {"lower": 0, "ordered": false, "unique": false},
                },
                "targetEnd": {
                    "type": "ix://acme/orders/Flow",
                    "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
                },
            }],
        });
        let mut records = Vec::new();
        let refusal = read_object_type(
            "acme/orders",
            &type_value,
            "ix://acme/orders/Flow2",
            "$.types[0]",
            ObjectShape::Object,
            &mut records,
            &mut Vec::new(),
        )
        .expect_err("an unrecognized relationship direction refuses rather than panicking");
        assert!(
            refusal.detail.contains("sideways")
                && refusal
                    .detail
                    .contains("is not a direction this reader recognizes"),
            "{}",
            refusal.detail
        );
    }

    /// FR-056 "Meaning binding": "If an IR node is not valid for its
    /// construct's meaning under FR-154's construct validity rule, then the
    /// compiler SHALL refuse it with `invalid_model_binding`/
    /// `malformed-declaration`." A `types[]` entry bound to the population
    /// meaning is such a node.
    #[trace("TC-146", "FR-056-AC-3")]
    #[test]
    fn refuses_a_type_definition_bound_to_the_population_meaning_as_malformed() {
        let document = wire_envelope(
            "acme/orders",
            serde_json::json!([wire_construct(
                "acme/orders",
                "happened",
                meaning::POPULATION,
                serde_json::json!({}),
            )]),
            serde_json::json!([wire_type(
                "ix://acme/orders/OrderPlaced",
                serde_json::json!({"module": "acme/orders", "name": "happened"}),
                serde_json::json!({}),
            )]),
        )
        .to_string()
        .into_bytes();
        let refusals = read_records("acme/orders", &parse_document(&document))
            .expect_err("a type definition bound to the population meaning refuses");
        assert_eq!(refusals.len(), 1);
        assert_eq!(refusals[0].code, Code::InvalidModelBinding);
        assert!(matches!(
            &refusals[0].cause,
            ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                if node == "ix://acme/orders/OrderPlaced"
                    && *member == MemberPath::type_definition().name("kind")
        ));
    }

    fn money_field(name: &str, type_ref: &str) -> Value {
        serde_json::json!({
            "identity": format!("ix://acme/orders/Money/{name}"),
            "name": name,
            "typeRef": type_ref,
            "presence": "required",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
        })
    }

    fn money(extra: Value) -> Value {
        let mut node = serde_json::json!({
            "identity": "ix://acme/orders/Money",
            "fields": [
                money_field("amount_minor", "ix://filament/native/Integer"),
                money_field("paid", "ix://filament/native/Boolean"),
                money_field("created_at", "ix://filament/native/Timestamp"),
            ],
        });
        if let (Some(node), Some(extra)) = (node.as_object_mut(), extra.as_object()) {
            for (key, value) in extra {
                node.insert(key.clone(), value.clone());
            }
        }
        node
    }

    fn read_money(extra: Value) -> Result<Vec<DomainPackageRecord>, ModelRefusal> {
        let mut records = Vec::new();
        read_record_value_type(
            "acme/orders",
            &money(extra),
            "ix://acme/orders/Money",
            "$.types[0]",
            &HashMap::from([
                ("ix://acme/orders/Money", meaning::RECORD_VALUE_TYPE),
                ("ix://acme/orders/Base", meaning::RECORD_VALUE_TYPE),
                ("ix://acme/orders/Order", meaning::OBJECT_TYPE),
                ("ix://acme/orders/Placed", meaning::PERSISTENCE_INTERFACE),
            ]),
            &mut records,
            OperationNames::OwnerRefuses,
            &mut Vec::new(),
        )
        .map(|()| records)
    }

    /// A record value type (FR-208-AC-4) reads as its own record kind, never
    /// an `ObjectTypeRecord`, followed by one field member per field, each
    /// owned by the record value type.
    #[trace("TC-146", "FR-056-AC-3")]
    #[test]
    fn reads_a_record_value_type_and_its_fields() {
        let key = |node: &str| declaration_key("acme/orders", node);
        let records = read_money(serde_json::json!({})).expect("Money reads");
        assert_eq!(records.len(), 4);
        assert_eq!(
            records[0],
            DomainPackageRecord::RecordValueType(RecordValueTypeRecord {
                key: key("ix://acme/orders/Money"),
                identity_fields: Vec::new(),
                supertypes: Vec::new(),
            })
        );
        for (record, (name, native)) in records[1..].iter().zip([
            ("amount_minor", NativeValueType::Integer),
            ("paid", NativeValueType::Boolean),
            ("created_at", NativeValueType::Timestamp),
        ]) {
            let DomainPackageRecord::FieldMember(field) = record else {
                panic!("a field member follows its record value type")
            };
            assert_eq!(field.key, key(&format!("ix://acme/orders/Money/{name}")));
            assert_eq!(field.owner, key("ix://acme/orders/Money"));
            assert_eq!(field.value_type, ValueTypeRef::Native(native));
        }
    }

    /// A record value type with a foreign supertype, an inline relationship
    /// or no field remains a reader refusal. Identity fields and operations
    /// are retained for the charged FR-208 normalization binder. A supertype
    /// of another meaning (an object type, an event type) refuses
    /// `malformed-declaration` at that entry; a record value type supertype
    /// preserves its declared ancestry; one naming no type is a dangling reference.
    #[trace("TC-146", "FR-056-AC-3")]
    #[test]
    fn refuses_a_record_value_type_its_meaning_does_not_admit() {
        for (extra, code, node, detail) in [
            (
                serde_json::json!({"supertypes": ["ix://acme/orders/Order"]}),
                Code::InvalidModelBinding,
                "ix://acme/orders/Money",
                "$.types[0].supertypes[0]:",
            ),
            (
                serde_json::json!({"supertypes": ["ix://acme/orders/Base", "ix://acme/orders/Placed"]}),
                Code::InvalidModelBinding,
                "ix://acme/orders/Money",
                "$.types[0].supertypes[1]:",
            ),
            (
                serde_json::json!({"supertypes": ["ix://acme/orders/Placed"]}),
                Code::InvalidModelBinding,
                "ix://acme/orders/Money",
                "$.types[0].supertypes[0]:",
            ),
            (
                serde_json::json!({"supertypes": ["ix://acme/orders/Ghost"]}),
                Code::DanglingReference,
                "ix://acme/orders/Money",
                "$.types[0].supertypes[0]:",
            ),
            (
                serde_json::json!({"relationships": [{"identity": "ix://acme/orders/relationship/Money-owner-Owner"}]}),
                Code::InvalidModelBinding,
                "ix://acme/orders/relationship/Money-owner-Owner",
                "$.types[0].relationships[0]:",
            ),
        ] {
            let refusal = read_money(extra.clone()).expect_err("Money refuses");
            assert_eq!(refusal.code, code, "{extra}");
            let named = match &refusal.cause {
                ModelRefusalCause::IntakeMalformedDeclaration { node, .. }
                | ModelRefusalCause::UnsupportedDeclarationForm { node, .. } => node,
                ModelRefusalCause::UnknownGeneral { supertype, .. } => &supertype.node,
                other => panic!("{extra}: {other:?}"),
            };
            assert_eq!(named, node, "{extra}");
            assert!(
                refusal.detail.starts_with(detail),
                "{extra}: {}",
                refusal.detail
            );
        }
    }

    /// The wire shape TC-458's fixture declares for `VersionNumber`: an
    /// integer scalar bound `0..=1000`.
    fn version_number(extra: Value) -> Value {
        let mut node = serde_json::json!({
            "identity": "ix://acme/orders/VersionNumber",
            "scalar": "integer",
            "constraints": [
                {"keyword": "min", "operands": {"value": "0"}},
                {"keyword": "max", "operands": {"value": "1000"}},
            ],
        });
        if let (Some(node), Some(extra)) = (node.as_object_mut(), extra.as_object()) {
            for (key, value) in extra {
                node.insert(key.clone(), value.clone());
            }
        }
        node
    }

    fn read_version_number(extra: Value) -> Result<ScalarTypeRecord, ModelRefusal> {
        read_value_type(
            "acme/orders",
            &version_number(extra),
            "ix://acme/orders/VersionNumber",
            "$.types[0]",
        )
    }

    fn rational_value_type(constraints: Vec<Value>, unit: Option<Value>) -> Value {
        let mut value = serde_json::json!({
            "identity": "ix://acme/orders/Ratio",
            "scalar": "rational",
            "constraints": constraints,
        });
        if let Some(unit) = unit {
            value["unit"] = unit;
        }
        value
    }

    fn rational_constraint(keyword: &str, value: Value) -> Value {
        serde_json::json!({
            "identity": format!("ix://acme/orders/constraint/Ratio/{keyword}"),
            "keyword": keyword,
            "operands": {"value": value},
            "appliesTo": "ix://acme/orders/Ratio",
        })
    }

    fn read_ratio(
        constraints: Vec<Value>,
        unit: Option<Value>,
    ) -> Result<ScalarTypeRecord, ModelRefusal> {
        let value = rational_value_type(constraints, unit);
        read_value_type(
            "acme/orders",
            &value,
            "ix://acme/orders/Ratio",
            "$.types[0]",
        )
    }

    /// FR-505-AC-1/2: bounded exact Rational constraints are order independent;
    /// the empty form remains unbounded and carries no inferred domain.
    #[trace("FR-505-AC-1", "FR-505-AC-2", "TC-1300")]
    #[test]
    fn reads_bounded_and_unbounded_rational_value_types() {
        let record = read_ratio(
            vec![
                rational_constraint("maxDenominator", serde_json::json!(12)),
                rational_constraint("minNumerator", serde_json::json!(-3)),
                rational_constraint("minDenominator", serde_json::json!(1)),
                rational_constraint("maxNumerator", serde_json::json!(7)),
            ],
            None,
        )
        .expect("bounded Ratio reads");
        let ScalarValueDomain::Rational {
            domain: Some(domain),
            unit: None,
        } = record.domain
        else {
            panic!(
                "expected bounded dimensionless Rational, got {:?}",
                record.domain
            );
        };
        assert_eq!(domain.numerator().lower(), &Integer::from(-3_i64));
        assert_eq!(domain.numerator().upper(), &Integer::from(7_i64));
        assert_eq!(domain.denominator().lower(), &Integer::one());
        assert_eq!(domain.denominator().upper(), &Integer::from(12_i64));

        let unbounded =
            read_ratio(Vec::new(), None).expect("empty constraints mean unbounded Rational");
        assert!(matches!(
            unbounded.domain,
            ScalarValueDomain::Rational {
                domain: None,
                unit: None
            }
        ));
    }

    /// FR-505-AC-2/3: applicability, duplicate keywords, missing keywords and
    /// strict operand shapes refuse at their prescribed member path.
    #[trace("FR-505-AC-2", "FR-505-AC-3", "TC-1300")]
    #[test]
    fn rational_constraint_refusal_keeps_first_defect_and_exact_locus() {
        let complete = || {
            vec![
                rational_constraint("minNumerator", serde_json::json!(-3)),
                rational_constraint("maxNumerator", serde_json::json!(7)),
                rational_constraint("minDenominator", serde_json::json!(1)),
                rational_constraint("maxDenominator", serde_json::json!(12)),
            ]
        };
        let mut duplicate = complete();
        duplicate.push(rational_constraint("maxNumerator", serde_json::json!(6)));
        let refusal = read_ratio(duplicate, None).expect_err("duplicate keyword refuses");
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        assert!(
            refusal.detail.starts_with("$.types[0].constraints[4]:"),
            "{refusal:?}"
        );
        assert!(matches!(
            &refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { member, .. }
                if member.to_string() == "TypeDefinition.constraints[4].keyword"
        ));

        let mut missing = complete();
        missing.retain(|constraint| constraint["keyword"] != "minDenominator");
        let refusal = read_ratio(missing, None).expect_err("missing keyword refuses");
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        assert!(
            refusal.detail.contains("minDenominator: missing"),
            "{refusal:?}"
        );

        let mut malformed = complete();
        malformed[1]["operands"] = serde_json::json!({"value": 1.5, "extra": 0});
        let refusal = read_ratio(malformed, None).expect_err("malformed operand refuses");
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        assert!(
            refusal.detail.starts_with("$.types[0].constraints[1]:"),
            "{refusal:?}"
        );
        assert!(matches!(
            &refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { member, .. }
                if member.to_string() == "TypeDefinition.constraints[1].operands"
        ));
    }

    /// The refusal of one defective `Ratio`, as its code, the exact member
    /// path it names and the full detail.
    fn ratio_refusal(constraints: Vec<Value>) -> (Code, String, String) {
        let refusal = read_ratio(constraints, None).expect_err("a defective Ratio refuses");
        let member = match &refusal.cause {
            ModelRefusalCause::IntakeMalformedDeclaration { member, .. }
            | ModelRefusalCause::UnsupportedDeclarationForm { member, .. } => member.to_string(),
            other => panic!("not an intake refusal of a member: {other:?}"),
        };
        (refusal.code, member, refusal.detail)
    }

    fn with_foreign_applies_to(mut constraint: Value) -> Value {
        constraint["appliesTo"] = serde_json::json!("ix://acme/orders/Other");
        constraint
    }

    /// FR-505-AC-8 (TC-1300 row 11): when a `Ratio` carries two defects only
    /// the earlier defect row is reported, once.
    #[trace("FR-505-AC-8", "TC-1300")]
    #[test]
    fn two_rational_defects_report_only_the_earlier_row() {
        let min_length = || rational_constraint("minLength", serde_json::json!(0));
        let max_numerator = |value: Value| rational_constraint("maxNumerator", value);
        let complete = |skip: &str| -> Vec<Value> {
            [
                ("minNumerator", -3),
                ("maxNumerator", 7),
                ("minDenominator", 1),
                ("maxDenominator", 12),
            ]
            .into_iter()
            .filter(|(keyword, _)| *keyword != skip)
            .map(|(keyword, value)| rational_constraint(keyword, serde_json::json!(value)))
            .collect()
        };
        let report = |constraints: Vec<Value>| ratio_refusal(constraints);

        // minLength with maxNumerator given twice: minLength.
        let mut constraints = complete("");
        constraints.push(min_length());
        constraints.push(max_numerator(serde_json::json!(6)));
        let (code, member, detail) = report(constraints);
        assert_eq!(code, Code::UnsupportedConstruct, "{detail}");
        assert_eq!(member, "TypeDefinition.constraints[4].keyword");
        assert!(detail.contains("minLength"), "{detail}");

        // A foreign appliesTo with maxNumerator given twice: the appliesTo.
        let mut constraints = complete("");
        constraints.push(with_foreign_applies_to(max_numerator(serde_json::json!(6))));
        constraints.push(max_numerator(serde_json::json!(5)));
        let (code, member, detail) = report(constraints);
        assert_eq!(code, Code::InvalidModelBinding, "{detail}");
        assert_eq!(member, "TypeDefinition.constraints[4].appliesTo");

        // minLength with a foreign appliesTo: minLength.
        let mut constraints = complete("");
        constraints.push(with_foreign_applies_to(min_length()));
        constraints.push(with_foreign_applies_to(max_numerator(serde_json::json!(6))));
        let (code, member, detail) = report(constraints);
        assert_eq!(code, Code::UnsupportedConstruct, "{detail}");
        assert_eq!(member, "TypeDefinition.constraints[4].keyword");
        assert!(detail.contains("minLength"), "{detail}");

        // maxNumerator twice with minDenominator removed: the repeated keyword.
        let mut constraints = complete("minDenominator");
        constraints.push(max_numerator(serde_json::json!(6)));
        let (code, member, detail) = report(constraints);
        assert_eq!(code, Code::InvalidModelBinding, "{detail}");
        assert_eq!(member, "TypeDefinition.constraints[3].keyword");
        assert!(detail.contains("maxNumerator"), "{detail}");

        // minDenominator removed with maxNumerator 1.5: the missing keyword.
        let mut constraints = complete("minDenominator");
        constraints[1] = max_numerator(serde_json::json!(1.5));
        let (code, member, detail) = report(constraints);
        assert_eq!(code, Code::InvalidModelBinding, "{detail}");
        assert_eq!(member, "TypeDefinition.constraints");
        assert!(detail.contains("minDenominator: missing"), "{detail}");

        // maxNumerator 1.5 with minNumerator 8: the operand.
        let mut constraints = complete("");
        constraints[0] = rational_constraint("minNumerator", serde_json::json!(8));
        constraints[1] = max_numerator(serde_json::json!(1.5));
        let (code, member, detail) = report(constraints);
        assert_eq!(code, Code::InvalidModelBinding, "{detail}");
        assert_eq!(member, "TypeDefinition.constraints[1].operands");

        // maxDenominator 0.5 listed first with maxNumerator 1.5: maxNumerator.
        let constraints = vec![
            rational_constraint("maxDenominator", serde_json::json!(0.5)),
            max_numerator(serde_json::json!(1.5)),
            rational_constraint("minNumerator", serde_json::json!(-3)),
            rational_constraint("minDenominator", serde_json::json!(1)),
        ];
        let (code, member, detail) = report(constraints);
        assert_eq!(code, Code::InvalidModelBinding, "{detail}");
        assert_eq!(member, "TypeDefinition.constraints[1].operands");
        assert!(detail.contains("maxNumerator"), "{detail}");
    }

    /// FR-505-AC-4/7: package-wide binding checks refuse member-level
    /// Rational constraint restatements and a unit name absent from the unit
    /// namespace.
    #[trace("FR-505-AC-4", "FR-505-AC-7", "TC-1300")]
    #[test]
    fn rational_site_constraints_and_missing_units_are_refused() {
        let ratio = "ix://acme/orders/Ratio";
        let types = vec![serde_json::json!({
            "identity": ratio,
            "scalar": "rational",
            "unit": "ix://filament/unit/m",
            "fields": [{
                "identity": "ix://acme/orders/Holder/ratio",
                "typeRef": ratio,
                "constraints": [{"keyword": "maxDenominator"}],
            }],
            "operations": [{"params": [{
                "identity": "ix://acme/orders/Holder/read/value",
                "typeRef": ratio,
                "constraints": [{"keyword": "minNumerator"}],
            }]}],
        })];
        let rational_types = std::collections::BTreeSet::from([ratio.to_owned()]);
        let mut refusals = Vec::new();
        check_rational_member_constraints(
            &types,
            &rational_types,
            &serde_json::json!({"units": []}),
            &mut refusals,
        );
        assert_eq!(
            refusals.len(),
            3,
            "one refusal per defective locus: {refusals:?}"
        );
        assert!(refusals.iter().any(|refusal| {
            refusal.code == Code::MissingDeclaration
                && refusal.detail.contains("TypeDefinition.unit")
        }));
        assert!(refusals.iter().any(|refusal| {
            refusal.code == Code::InvalidModelBinding && refusal.detail.contains("fields[0]")
        }));
        assert!(refusals.iter().any(|refusal| {
            refusal.code == Code::InvalidModelBinding && refusal.detail.contains("params[0]")
        }));
    }

    fn integer_bounds(record: &ScalarTypeRecord) -> (i128, i128) {
        match &record.domain {
            ScalarValueDomain::Integer { lower, upper } => (*lower, *upper),
            other => panic!("expected integer scalar domain, got {other:?}"),
        }
    }

    /// FR-056's `value-type/v1` scalar reader admits a bound
    /// integer value type, reading its `min`/`max` constraints structurally
    /// into a [`ScalarTypeRecord`] -- never by parsing a rendered
    /// `Int[lo,hi]` string.
    #[trace("TC-458", "FR-103-AC-1")]
    #[test]
    fn reads_a_bound_integer_value_type() {
        let record = read_version_number(serde_json::json!({})).expect("VersionNumber reads");
        assert_eq!(
            record,
            ScalarTypeRecord {
                key: declaration_key("acme/orders", "ix://acme/orders/VersionNumber"),
                domain: ScalarValueDomain::Integer {
                    lower: 0,
                    upper: 1000,
                },
            }
        );
    }

    /// A Text value type `Title` as the model document writes it
    /// (FR-056-AC-37): the three constraints in the order given.
    fn title(constraints: &[(&str, Value)]) -> Value {
        let constraints: Vec<Value> = constraints
            .iter()
            .enumerate()
            .map(|(position, (keyword, operands))| {
                serde_json::json!({
                    "identity": format!("ix://acme/orders/constraint/Title/{keyword}-{position}"),
                    "keyword": keyword,
                    "operands": operands,
                    "appliesTo": "ix://acme/orders/Title",
                })
            })
            .collect();
        serde_json::json!({
            "identity": "ix://acme/orders/Title",
            "scalar": "string",
            "constraints": constraints,
        })
    }

    type TitleConstraints = Vec<(&'static str, Value)>;

    fn base_title() -> TitleConstraints {
        vec![
            ("minLength", serde_json::json!({"value": 1})),
            ("maxLength", serde_json::json!({"value": 8})),
            ("format", serde_json::json!({"name": "text-profile:nfc"})),
        ]
    }

    fn read_title(constraints: &[(&'static str, Value)]) -> Result<ScalarTypeRecord, ModelRefusal> {
        read_value_type(
            "acme/orders",
            &title(constraints),
            "ix://acme/orders/Title",
            "$.types[0]",
        )
    }

    fn text_domain(record: &ScalarTypeRecord) -> (u64, u64, TextProfile) {
        match &record.domain {
            ScalarValueDomain::Text(text) => (text.min(), text.max(), text.profile()),
            other => panic!("expected a Text domain, got {other:?}"),
        }
    }

    /// TC-1044 step 1 (FR-056-AC-37): a value type of `scalar` `string` with
    /// `minLength`, `maxLength` and a `text-profile:` `format` reads as
    /// `Text[min, max; profile]`, for each of the six profiles, the
    /// constraints in any order, and bounds `0, 0` and `3, 3`.
    #[trace("TC-1044", "FR-056-AC-37")]
    #[test]
    fn reads_a_text_value_type() {
        let record = read_title(&base_title()).expect("Title reads");
        assert_eq!(
            record.key,
            declaration_key("acme/orders", "ix://acme/orders/Title")
        );
        assert_eq!(text_domain(&record), (1, 8, TextProfile::Nfc));
        for profile in TextProfile::ALL {
            let mut constraints = base_title();
            constraints[2].1 =
                serde_json::json!({"name": format!("text-profile:{}", profile.as_str())});
            let record = read_title(&constraints).expect("each profile reads");
            assert_eq!(text_domain(&record), (1, 8, profile));
        }
        let mut reordered = base_title();
        reordered.reverse();
        assert_eq!(
            read_title(&reordered).expect("any order reads"),
            read_title(&base_title()).expect("Title reads")
        );
        for (min, max) in [(0, 0), (3, 3)] {
            let mut constraints = base_title();
            constraints[0].1 = serde_json::json!({"value": min});
            constraints[1].1 = serde_json::json!({"value": max});
            let record = read_title(&constraints).expect("the bounds read");
            assert_eq!(text_domain(&record), (min, max, TextProfile::Nfc));
        }
    }

    /// TC-1044 step 2 (FR-056-AC-38), the rows the Text reader decides: each
    /// defect refuses at `Title` with its code and names what the row names,
    /// in the paragraph's order.
    #[trace("TC-1044", "FR-056-AC-38")]
    #[test]
    fn refuses_a_defective_text_value_type_in_the_reader_order() {
        let with = |edit: &dyn Fn(&mut TitleConstraints)| {
            let mut constraints = base_title();
            edit(&mut constraints);
            constraints
        };
        let profile = |name: &str| serde_json::json!({"name": format!("text-profile:{name}")});
        let bounds = |min: u64, max: u64| {
            move |constraints: &mut TitleConstraints| {
                constraints[0].1 = serde_json::json!({"value": min});
                constraints[1].1 = serde_json::json!({"value": max});
            }
        };
        let cases: Vec<(&str, TitleConstraints, Code, &str)> = vec![
            (
                "(b) pattern",
                with(&|c| {
                    c.push((
                        "pattern",
                        serde_json::json!({"dialect": "ecma-262", "regex": "^a"}),
                    ))
                }),
                Code::UnsupportedConstruct,
                "constraints:pattern",
            ),
            (
                "(c) format email:rfc",
                with(&|c| c[2].1 = serde_json::json!({"name": "email:rfc"})),
                Code::UnsupportedConstruct,
                "constraints:format",
            ),
            (
                "(d) second minLength",
                with(&|c| c.push(("minLength", serde_json::json!({"value": 2})))),
                Code::InvalidModelBinding,
                "\"minLength\" is declared twice",
            ),
            (
                "(e) no format",
                with(&|c| {
                    c.pop();
                }),
                Code::UnsupportedConstruct,
                ":profile",
            ),
            (
                "(f) no minLength",
                with(&|c| {
                    c.remove(0);
                }),
                Code::InvalidModelBinding,
                "minLength: missing",
            ),
            (
                "(g) no maxLength",
                with(&|c| {
                    c.remove(1);
                }),
                Code::InvalidModelBinding,
                "maxLength: missing",
            ),
        ];
        for (row, constraints, code, naming) in cases {
            let refusal = read_title(&constraints).expect_err(row);
            assert_eq!(refusal.code, code, "{row}");
            let (ModelRefusalCause::IntakeMalformedDeclaration { node, .. }
            | ModelRefusalCause::UnsupportedDeclarationForm { node, .. }) = &refusal.cause
            else {
                panic!("{row}: {:?}", refusal.cause);
            };
            assert_eq!(node, "ix://acme/orders/Title", "{row}: at the value type");
            assert!(
                refusal.detail.starts_with("$.types[0]") && refusal.detail.contains(naming),
                "{row}: {}",
                refusal.detail
            );
        }
    }

    /// FSpec FR-322-AC-44, TC-280 MA-14 and MA-15 (FSL FR-056-AC-11): a profile
    /// outside the six (`nfx`, `NFC`, `casefold`), bounds outside
    /// `0 <= min <= max`, and both together read as an unchecked Text domain
    /// carrying the declared bounds and profile; the refusal is at field typing.
    #[trace("TC-1044", "FR-056-AC-11")]
    #[test]
    fn reads_an_ill_bound_or_unsupported_profile_text_value_type() {
        let with = |edit: &dyn Fn(&mut TitleConstraints)| {
            let mut constraints = base_title();
            edit(&mut constraints);
            constraints
        };
        let profile = |name: &str| serde_json::json!({"name": format!("text-profile:{name}")});
        let bounds = |min: u64, max: u64| {
            move |constraints: &mut TitleConstraints| {
                constraints[0].1 = serde_json::json!({"value": min});
                constraints[1].1 = serde_json::json!({"value": max});
            }
        };
        let cases: Vec<(&str, TitleConstraints, (u64, u64, &str))> = vec![
            (
                "(h) profile nfx",
                with(&|c| c[2].1 = profile("nfx")),
                (1, 8, "nfx"),
            ),
            (
                "(i) profile NFC",
                with(&|c| c[2].1 = profile("NFC")),
                (1, 8, "NFC"),
            ),
            ("(j) bounds 5 and 2", with(&bounds(5, 2)), (5, 2, "nfc")),
            (
                "(k) bounds 5 and 2, profile nfx",
                with(&|c| {
                    bounds(5, 2)(c);
                    c[2].1 = profile("nfx");
                }),
                (5, 2, "nfx"),
            ),
        ];
        for (row, constraints, (min, max, name)) in cases {
            let record =
                read_title(&constraints).unwrap_or_else(|refusal| panic!("{row}: {refusal:?}"));
            assert_eq!(
                record.domain,
                ScalarValueDomain::UncheckedText {
                    min,
                    max,
                    profile: name.to_owned(),
                },
                "{row}"
            );
        }
    }

    /// TC-1044 step 2, the last row (FR-056-AC-38): a member typed native
    /// `String` that carries `textProfile` refuses `declaration-form` at that
    /// member, naming `textProfile`.
    #[trace("TC-1044", "FR-056-AC-38")]
    #[test]
    fn refuses_a_text_profile_on_a_string_member() {
        let field = serde_json::json!({
            "identity": "ix://acme/orders/Note/label",
            "typeRef": "ix://filament/native/String",
            "presence": "required",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "textProfile": "nfc",
        });
        let refusal = read_field_member(
            "acme/orders",
            "ix://acme/orders/Note",
            &field,
            "$.fields[0]",
            0,
        )
        .expect_err("textProfile on a String member");
        assert_eq!(refusal.code, Code::UnsupportedConstruct);
        let ModelRefusalCause::UnsupportedDeclarationForm { what, member, .. } = &refusal.cause
        else {
            panic!("declaration-form, not {:?}", refusal.cause);
        };
        assert_eq!(what, "textProfile");
        assert_eq!(
            member,
            &MemberPath::from_document_location("$.fields[0]").child("textProfile")
        );
    }

    /// FR-056-AC-16 (TC-911 step 1): a bound beyond +/-2^53 arrives as a
    /// canonical decimal string and reads exactly, up to the i128 limits;
    /// small bounds use the same exact-string wire form.
    #[trace("TC-911", "FR-056-AC-16")]
    #[test]
    fn reads_decimal_string_bounds_up_to_i128() {
        for (upper, expected) in [
            (
                serde_json::json!("18446744073709551615"),
                i128::from(u64::MAX),
            ),
            (
                serde_json::json!("9223372036854775808"),
                9_223_372_036_854_775_808,
            ),
            (
                serde_json::json!("170141183460469231731687303715884105727"),
                i128::MAX,
            ),
            (serde_json::json!("1000"), 1000),
        ] {
            let record = read_version_number(serde_json::json!({"constraints": [
                {"keyword": "min", "operands": {"value": "0"}},
                {"keyword": "max", "operands": {"value": upper}},
            ]}))
            .unwrap_or_else(|refusal| panic!("{upper}: {refusal:?}"));
            assert_eq!(integer_bounds(&record).1, expected, "{upper}");
        }
        let record = read_version_number(serde_json::json!({"constraints": [
            {"keyword": "min", "operands": {"value": "-170141183460469231731687303715884105728"}},
            {"keyword": "max", "operands": {"value": "0"}},
        ]}))
        .expect("i128::MIN reads");
        assert_eq!(integer_bounds(&record).0, i128::MIN);
    }

    /// Local FR-056 integer intake, with FCD FR-144's effective-range rules,
    /// maps an unbounded integer subject to the JCS-safe effective
    /// range, while inclusive and exclusive bounds narrow that range without
    /// converting the exact decimal-string operands through a floating point
    /// value.
    #[trace("FR-056")]
    #[test]
    fn reads_effective_integer_range_and_exclusive_bounds() {
        let unbounded = read_version_number(serde_json::json!({
            "constraints": []
        }))
        .expect("an unbounded integer uses the safe effective range");
        assert_eq!(integer_bounds(&unbounded).0, -9_007_199_254_740_991);
        assert_eq!(integer_bounds(&unbounded).1, 9_007_199_254_740_991);

        let explicit_wide = read_version_number(serde_json::json!({
            "constraints": [
                {"keyword": "min", "operands": {"value": "-9007199254740992"}},
                {"keyword": "max", "operands": {"value": "9007199254740992"}},
            ]
        }))
        .expect("explicit bounds replace the safe defaults");
        assert_eq!(integer_bounds(&explicit_wide).0, -9_007_199_254_740_992);
        assert_eq!(integer_bounds(&explicit_wide).1, 9_007_199_254_740_992);

        let narrowed = read_version_number(serde_json::json!({
            "constraints": [
                {"keyword": "exclusiveMin", "operands": {"value": "-1"}},
                {"keyword": "exclusiveMax", "operands": {"value": "100"}},
            ]
        }))
        .expect("exclusive integer bounds read");
        assert_eq!(integer_bounds(&narrowed).0, 0);
        assert_eq!(integer_bounds(&narrowed).1, 99);
    }

    /// Competing inclusive/exclusive bounds tighten each side independent of
    /// declaration order; the safe default applies only to an absent side.
    #[trace("FR-056")]
    #[test]
    fn reads_mixed_integer_bounds_and_half_bound_defaults() {
        for (min, exclusive_min, max, exclusive_max, expected) in [
            ("10", "0", "90", "100", (10, 90)),
            ("0", "10", "100", "90", (11, 89)),
        ] {
            let constraints = vec![
                serde_json::json!({"keyword": "min", "operands": {"value": min}}),
                serde_json::json!({"keyword": "exclusiveMin", "operands": {"value": exclusive_min}}),
                serde_json::json!({"keyword": "max", "operands": {"value": max}}),
                serde_json::json!({"keyword": "exclusiveMax", "operands": {"value": exclusive_max}}),
            ];
            for reverse in [false, true] {
                let mut ordered = constraints.clone();
                if reverse {
                    ordered.reverse();
                }
                let record = read_version_number(serde_json::json!({"constraints": ordered}))
                    .expect("mixed bounds intersect without last-wins behavior");
                assert_eq!(integer_bounds(&record), expected, "reverse={reverse}");
            }
        }
        for (keyword, value, expected) in [
            (
                "min",
                "-9007199254740992",
                (-9_007_199_254_740_992, 9_007_199_254_740_991),
            ),
            (
                "max",
                "9007199254740992",
                (-9_007_199_254_740_991, 9_007_199_254_740_992),
            ),
        ] {
            let record = read_version_number(serde_json::json!({"constraints": [
                {"keyword": keyword, "operands": {"value": value}},
            ]}))
            .expect("one explicit wide side replaces only its own default");
            assert_eq!(integer_bounds(&record), expected, "{keyword}");
        }
    }

    /// The adjacent representable endpoints admit exactly; the exterior
    /// exclusive endpoints refuse instead of wrapping, clamping or panicking.
    #[trace("FR-056")]
    #[test]
    fn integer_exclusive_endpoints_are_checked_in_i128() {
        for (keyword, value, expected) in [
            (
                "exclusiveMin",
                i128::MIN,
                (i128::MIN + 1, 9_007_199_254_740_991),
            ),
            (
                "exclusiveMax",
                i128::MAX,
                (-9_007_199_254_740_991, i128::MAX - 1),
            ),
        ] {
            let record = read_version_number(serde_json::json!({"constraints": [
                {"keyword": keyword, "operands": {"value": value.to_string()}},
            ]}))
            .expect("an exclusive endpoint with a representable neighbor admits");
            assert_eq!(integer_bounds(&record), expected, "{keyword}");
        }
        for (keyword, value, reason) in [
            (
                "exclusiveMin",
                i128::MAX,
                "exclusiveMin: bound has no representable successor",
            ),
            (
                "exclusiveMax",
                i128::MIN,
                "exclusiveMax: bound has no representable predecessor",
            ),
        ] {
            let refusal = read_version_number(serde_json::json!({"constraints": [
                {"keyword": keyword, "operands": {"value": value.to_string()}},
            ]}))
            .expect_err("an exterior exclusive bound refuses");
            assert_eq!(refusal.code, Code::InvalidModelBinding);
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::IntakeMalformedDeclaration {
                    node: "$.types[0].constraints[0]".to_owned(),
                    artifact: None,
                    span: None,
                    member: MemberPath::type_definition()
                        .name("constraints")
                        .index(0)
                        .name(keyword),
                }
            );
            assert_eq!(
                refusal.detail,
                format!("$.types[0].constraints[0]: {reason}")
            );
        }
    }

    /// Every malformed or unsupported bound-scalar wire shape this reader
    /// refuses -- structurally, from the constraint's own typed `keyword`/
    /// `operands.value` fields, never from a rendered `Int[lo,hi]` string.
    /// Every row asserts the reader's own full detail text, not just its
    /// location prefix, so a reader that ignores the actual scalar keyword,
    /// the actual failing constraint keyword, or one side of a half-bounded
    /// domain could not pass by accident.
    #[trace("TC-458", "FR-103-AC-1")]
    #[test]
    fn refuses_a_malformed_or_unsupported_bound_scalar() {
        for (extra, code, detail) in [
            (
                serde_json::json!({"scalar": "boolean"}),
                Code::UnsupportedConstruct,
                "$.types[0]: construct meaning/capability \
                 \"filament.meaning.model.value-type/v1:scalar=boolean\" has no reader yet",
            ),
            (
                serde_json::json!({"constraints": [
                    {"keyword": "min", "operands": {"value": "1000"}},
                    {"keyword": "max", "operands": {"value": "0"}},
                ]}),
                Code::InvalidModelBinding,
                "$.types[0]: constraints: lower bound 1000 is greater than upper bound 0",
            ),
            (
                serde_json::json!({"constraints": [
                    {"keyword": "min", "operands": {"value": "0"}},
                    {"keyword": "min", "operands": {"value": "1"}},
                    {"keyword": "max", "operands": {"value": "1000"}},
                ]}),
                Code::InvalidModelBinding,
                "$.types[0].constraints[1]: keyword: \"min\" is declared twice",
            ),
            (
                serde_json::json!({"constraints": [
                    {"keyword": "min", "operands": {"value": "zero"}},
                    {"keyword": "max", "operands": {"value": "1000"}},
                ]}),
                Code::InvalidModelBinding,
                "$.types[0].constraints[0]: operands.value: \"zero\" for keyword \"min\" is not a \
                 canonical decimal integer in i128::MIN..=i128::MAX",
            ),
            (
                serde_json::json!({"constraints": [
                    {"keyword": "min", "operands": {"value": true}},
                    {"keyword": "max", "operands": {"value": "1000"}},
                ]}),
                Code::InvalidModelBinding,
                "$.types[0].constraints[0]: operands.value: missing or not an integer",
            ),
            (
                serde_json::json!({"constraints": [
                    {"keyword": "min", "operands": {"value": "0"}},
                    {"keyword": "max", "operands": {"value": "170141183460469231731687303715884105728"}},
                ]}),
                Code::InvalidModelBinding,
                "$.types[0].constraints[1]: operands.value: \
                 \"170141183460469231731687303715884105728\" for keyword \"max\" is not a \
                 canonical decimal integer in i128::MIN..=i128::MAX",
            ),
            (
                serde_json::json!({"constraints": [
                    {"keyword": "min", "operands": {"value": "0"}},
                    {"keyword": "max", "operands": {"value": "0018"}},
                ]}),
                Code::InvalidModelBinding,
                "$.types[0].constraints[1]: operands.value: \"0018\" for keyword \"max\" is not \
                 a canonical decimal integer in i128::MIN..=i128::MAX",
            ),
            (
                serde_json::json!({"operations": [{"identity": "ix://acme/orders/VersionNumber/inc"}]}),
                Code::UnsupportedConstruct,
                "$.types[0].operations[0]: construct meaning/capability \
                 \"filament.meaning.model.value-type/v1:operations\" has no reader yet",
            ),
            (
                serde_json::json!({"relationships": [{"identity": "ix://acme/orders/relationship/VersionNumber-rel-Other"}]}),
                Code::InvalidModelBinding,
                "$.types[0].relationships[0]: a value type owns no relationship",
            ),
            (
                serde_json::json!({"supertypes": ["ix://acme/orders/Other"]}),
                Code::InvalidModelBinding,
                "$.types[0].supertypes[0]: a value type declares no supertype",
            ),
        ] {
            let refusal = read_version_number(extra.clone()).expect_err("VersionNumber refuses");
            assert_eq!(refusal.code, code, "{extra}");
            assert_eq!(refusal.detail, detail, "{extra}");
        }
    }

    /// A record-shaped `VALUE_TYPE` node (a non-empty `fields`, FCD's own
    /// `value_object`/`event` forms at the pinned rev) is not this reader's
    /// scalar shape at all: [`read_type_node`]'s own dispatch (not
    /// [`read_value_type`], which never sees this node) falls it through to
    /// the generic known-but-unsupported bucket -- the same refusal it got
    /// before [`read_value_type`] existed, never the scalar reader's own
    /// malformed/missing-declaration checks.
    #[trace("TC-458", "FR-103-AC-1")]
    #[test]
    fn refuses_a_record_shaped_value_type_as_unsupported_not_malformed() {
        let document = wire_envelope(
            "acme/orders",
            serde_json::json!([wire_construct(
                "acme/orders",
                "value_type",
                meaning::VALUE_TYPE,
                serde_json::json!({}),
            )]),
            serde_json::json!([wire_type(
                "ix://acme/orders/Money",
                serde_json::json!({"module": "acme/orders", "name": "value_type"}),
                serde_json::json!({
                    "scalar": "integer",
                    "fields": [wire_field(
                        "ix://acme/orders/Money/amount_minor",
                        "amount_minor",
                        "ix://filament/native/Integer",
                    )],
                }),
            )]),
        )
        .to_string()
        .into_bytes();
        let refusals = read_records("acme/orders", &parse_document(&document))
            .expect_err("a record-shaped value type refuses, never admits as a scalar");
        assert_eq!(
            refusals,
            vec![ModelRefusal {
                code: Code::UnsupportedConstruct,
                cause: ModelRefusalCause::UnsupportedDeclarationForm {
                    node: "ix://acme/orders/Money".to_owned(),
                    what: meaning::VALUE_TYPE.to_owned(),
                    member: MemberPath::type_definition(),
                },
                detail: format!(
                    "$.types[0]: construct meaning/capability {:?} has no reader yet",
                    meaning::VALUE_TYPE
                ),
            }]
        );
    }

    /// [`read_type_node`]'s own dispatch arm for `VALUE_TYPE` -- not just
    /// [`read_value_type`] called directly -- resolves a `types[]` entry
    /// into a [`DomainPackageRecord::ScalarType`] through the real
    /// `constructs[]`-meaning lookup [`read_records`] exercises end to end.
    /// Deleting the dispatch arm (while leaving [`read_value_type`] itself
    /// untouched) would leave every other test in this module green; this
    /// one would not.
    #[trace("TC-458", "FR-103-AC-1")]
    #[test]
    fn reads_a_bound_integer_value_type_through_the_real_dispatch() {
        let document = wire_envelope(
            "acme/orders",
            serde_json::json!([wire_construct(
                "acme/orders",
                "value_type",
                meaning::VALUE_TYPE,
                serde_json::json!({}),
            )]),
            serde_json::json!([wire_type(
                "ix://acme/orders/VersionNumber",
                serde_json::json!({"module": "acme/orders", "name": "value_type"}),
                serde_json::json!({
                    "scalar": "integer",
                    // `agent-ix-semantic-ir`'s own `CONSTRAINT_MEMBERS`
                    // requires every constraint's `identity`/`appliesTo`/
                    // `diagnosticCode`/`origin` present, since `read_records`
                    // (unlike `read_value_type` called directly) runs the
                    // full `validate_with_semantic_ir` schema/rules check
                    // first. `appliesTo` names the native scalar the value
                    // type binds (`ix://filament/native/Integer`), not
                    // `VersionNumber`'s own identity -- see
                    // `model_operations.rs`'s own matching fixture for why.
                    "constraints": [
                        {
                            "identity": "ix://acme/orders/VersionNumber/constraints/min",
                            "keyword": "min",
                            "operands": {"value": "0"},
                            "appliesTo": "ix://filament/native/Integer",
                            "diagnosticCode": "bound.min",
                            "origin": {"generated": {
                                "generatorIdentity": "ix://acme/orders/VersionNumber",
                                "generatorVersion": "1.0.0",
                                "inputIdentities": ["ix://acme/orders/VersionNumber"],
                            }},
                        },
                        {
                            "identity": "ix://acme/orders/VersionNumber/constraints/max",
                            "keyword": "max",
                            "operands": {"value": "1000"},
                            "appliesTo": "ix://filament/native/Integer",
                            "diagnosticCode": "bound.max",
                            "origin": {"generated": {
                                "generatorIdentity": "ix://acme/orders/VersionNumber",
                                "generatorVersion": "1.0.0",
                                "inputIdentities": ["ix://acme/orders/VersionNumber"],
                            }},
                        },
                    ],
                }),
            )]),
        )
        .to_string()
        .into_bytes();
        let records = read_records("acme/orders", &parse_document(&document))
            .expect("VersionNumber admits through the real dispatch");
        assert_eq!(
            records,
            vec![DomainPackageRecord::ScalarType(ScalarTypeRecord {
                key: declaration_key("acme/orders", "ix://acme/orders/VersionNumber"),
                domain: ScalarValueDomain::Integer {
                    lower: 0,
                    upper: 1000,
                },
            })]
        );
    }

    /// The package document of FR-056-AC-16's `Wide` scalar type: `min` the
    /// exact string `"0"` and `max` the raw JSON text `max_json`. Also returns
    /// the RFC 6901 pointer of the `max` operand.
    fn wide_document(max_json: &str) -> (Vec<u8>, String) {
        const SENTINEL: &str = "@@max@@";
        let constraint = |keyword: &str, value: Value| {
            serde_json::json!({
                "identity": format!("ix://acme/orders/Wide/constraints/{keyword}"),
                "keyword": keyword,
                "operands": {"value": value},
                "appliesTo": "ix://filament/native/Integer",
                "diagnosticCode": format!("bound.{keyword}"),
                "origin": {"generated": {
                    "generatorIdentity": "ix://acme/orders/Wide",
                    "generatorVersion": "1.0.0",
                    "inputIdentities": ["ix://acme/orders/Wide"],
                }},
            })
        };
        let document = wire_envelope(
            "acme/orders",
            serde_json::json!([wire_construct(
                "acme/orders",
                "value_type",
                meaning::VALUE_TYPE,
                serde_json::json!({}),
            )]),
            serde_json::json!([wire_type(
                "ix://acme/orders/Wide",
                serde_json::json!({"module": "acme/orders", "name": "value_type"}),
                serde_json::json!({
                    "scalar": "integer",
                    "constraints": [
                        constraint("min", serde_json::json!("0")),
                        constraint("max", Value::String(SENTINEL.to_owned())),
                    ],
                }),
            )]),
        );
        let pointer = "/types/0/constraints/1/operands/value".to_owned();
        assert_eq!(
            document.pointer(&pointer),
            Some(&Value::String(SENTINEL.to_owned())),
            "the max operand sits where the pointer says"
        );
        let text = document
            .to_string()
            .replace(&format!("\"{SENTINEL}\""), max_json);
        (text.into_bytes(), pointer)
    }

    /// FR-056-AC-16 (TC-911 step 1 and 2), through the package's one parse:
    /// `Wide` with `max` the string `"18446744073709551615"` admits and reads
    /// as `[0, 18446744073709551615]`; `max` the JSON number
    /// `18446744073709551615` refuses `noncanonical_wire`/`inexact-integer`
    /// at that number's pointer.
    #[trace("TC-911", "FR-056-AC-16")]
    #[test]
    fn a_wide_bound_is_a_decimal_string_and_a_wide_json_number_is_inexact() {
        for (max_json, upper) in [
            ("\"18446744073709551615\"", i128::from(u64::MAX)),
            ("\"9223372036854775808\"", 9_223_372_036_854_775_808),
            ("\"1000\"", 1000),
        ] {
            let (bytes, _) = wide_document(max_json);
            let records = read_records("acme/orders", &parse_document(&bytes))
                .expect("Wide with a canonical string bound admits at every magnitude");
            assert_eq!(
                records,
                vec![DomainPackageRecord::ScalarType(ScalarTypeRecord {
                    key: declaration_key("acme/orders", "ix://acme/orders/Wide"),
                    domain: ScalarValueDomain::Integer { lower: 0, upper },
                })],
                "{max_json}"
            );
        }

        let (bytes, pointer) = wide_document("18446744073709551615");
        let refusal =
            PackageDocument::parse(&bytes, fsl_foundation::IntakeLimits::default()).unwrap_err();
        assert_eq!(
            refusal,
            noncanonical_number(
                pointer.parse().unwrap(),
                Inexact::Integer,
                "18446744073709551615"
            )
        );
        assert_eq!(refusal.code, Code::NoncanonicalWire);
    }

    /// A canonical integer enumeration passes the real upstream reader but
    /// remains an explicit unsupported FSL capability, not a missing bound.
    #[trace("FR-056")]
    #[test]
    fn integer_enum_values_refuse_as_unsupported_through_the_real_dispatch() {
        let (bytes, _) = wide_document("\"1000\"");
        let mut document: Value = serde_json::from_slice(&bytes).expect("valid fixture JSON");
        document["types"][0]["constraints"] = serde_json::json!([{
            "identity": "ix://acme/orders/Wide/constraints/enumValues",
            "keyword": "enumValues",
            "operands": {"values": ["0", "1"]},
            "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": "bound.enumValues",
            "origin": {"generated": {
                "generatorIdentity": "ix://acme/orders/Wide",
                "generatorVersion": "1.0.0",
                "inputIdentities": ["ix://acme/orders/Wide"],
            }},
        }]);
        let refusals = read_records(
            "acme/orders",
            &parse_document(document.to_string().as_bytes()),
        )
        .expect_err("upstream-valid enumeration is not implemented by FSL");
        assert_eq!(
            refusals,
            vec![ModelRefusal {
                code: Code::UnsupportedConstruct,
                cause: ModelRefusalCause::UnsupportedDeclarationForm {
                    node: "ix://acme/orders/Wide/constraints/enumValues".to_owned(),
                    what: "filament.meaning.model.value-type/v1:constraints:enumValues".to_owned(),
                    member: MemberPath::type_definition().name("constraints").index(0),
                },
                detail: "$.types[0].constraints[0]: construct meaning/capability \
                         \"filament.meaning.model.value-type/v1:constraints:enumValues\" has no reader yet"
                    .to_owned(),
            }]
        );
    }

    /// FR-056 retains reader diagnostics before declaration admission.
    /// Pinned FCD FR-144 rejects even a JCS-exact JSON number at an integer
    /// constraint operand; this is not an FSL refinement criterion.
    #[trace("FR-056-AC-2", "FR-056-AC-16", "TC-911")]
    #[test]
    fn a_small_integer_json_number_bound_refuses_through_the_real_dispatch() {
        for (position, number) in [(0, serde_json::json!(0)), (1, serde_json::json!(1000))] {
            let (bytes, _) = wide_document("\"1000\"");
            let mut document: Value = serde_json::from_slice(&bytes).expect("valid fixture JSON");
            document["types"][0]["constraints"][position]["operands"]["value"] = number;
            let refusals = read_records(
                "acme/orders",
                &parse_document(document.to_string().as_bytes()),
            )
            .expect_err("integer operands require exact strings");
            assert_eq!(refusals.len(), 1);
            assert_eq!(refusals[0].code, Code::InvalidModelBinding);
            assert_eq!(
                refusals[0].cause,
                ModelRefusalCause::IntakeMalformedDeclaration {
                    node: "ix://acme/orders/Wide".to_owned(),
                    artifact: None,
                    span: None,
                    member: MemberPath::type_definition()
                        .name("constraints")
                        .index(position)
                        .name("operands")
                        .name("value"),
                }
            );
            // The validator's code and input path have no typed field.
            assert!(refusals[0].detail.contains(&format!(
                "/ir/types/0/constraints/{position}/operands/value"
            )));
            assert!(refusals[0]
                .detail
                .contains("agent-ix.semantic-ir.INVALID_OPERAND"));
        }
    }

    /// A construct's `meaning` is schema-free text to
    /// `agent-ix-semantic-ir` (`vocabulary.rs`'s `DECLARATION_REQUIRED`
    /// only requires it present and non-empty) -- FR-208's closed
    /// [`meaning::ALL`] list is entirely this reader's own vocabulary, so a
    /// meaning string outside it is schema-valid and reaches
    /// [`read_type_node`]'s final `other` arm as `malformed-declaration`,
    /// not `unsupported-construct`: an unrecognized meaning is not a known
    /// FR-208 shape this reader merely lacks a case for.
    #[trace("TC-146", "FR-056-AC-3")]
    #[test]
    fn refuses_a_meaning_outside_fr208_as_malformed_declaration() {
        let document = wire_envelope(
            "acme/orders",
            serde_json::json!([wire_construct(
                "acme/orders",
                "gadget",
                "acme.custom.meaning/v1",
                serde_json::json!({}),
            )]),
            serde_json::json!([wire_type(
                "ix://acme/orders/Gadget",
                serde_json::json!({"module": "acme/orders", "name": "gadget"}),
                serde_json::json!({}),
            )]),
        )
        .to_string()
        .into_bytes();
        let refusals = read_records("acme/orders", &parse_document(&document))
            .expect_err("a meaning outside FR-208 is not a declared vocabulary at all");
        assert_eq!(
            refusals,
            vec![ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::IntakeMalformedDeclaration {
                    node: "ix://acme/orders/Gadget".to_owned(),
                    artifact: None,
                    span: None,
                    member: MemberPath::new(MemberRoot::Constructs).name("meaning"),
                },
                detail: "$.types[0]: kind: resolves to \"acme.custom.meaning/v1\", outside \
                          FR-208 at constructs[].meaning"
                    .to_owned(),
            }]
        );
    }

    /// FR-056-AC-3's last clause (PR #200 review R2-4): "renaming a kind
    /// while keeping its meaning id changes no meaning or export." This
    /// reader dispatches purely on the construct's resolved `meaning`
    /// (FR-056-CON-3), never on `kind.name`/`kind.module`, so two documents
    /// whose only difference is the construct/type `kind` name (with the
    /// same `meaning::OBJECT_TYPE`) must read to the exact same record.
    #[trace("TC-146", "FR-056-AC-3")]
    #[test]
    fn renaming_a_kind_while_keeping_its_meaning_id_changes_no_record() {
        let document_named = |kind_name: &str| {
            wire_envelope(
                "acme/orders",
                serde_json::json!([wire_construct(
                    "acme/orders",
                    kind_name,
                    meaning::OBJECT_TYPE,
                    serde_json::json!({}),
                )]),
                serde_json::json!([wire_type(
                    "ix://acme/orders/Order",
                    serde_json::json!({"module": "acme/orders", "name": kind_name}),
                    serde_json::json!({"supertypes": [], "fields": [], "operations": []}),
                )]),
            )
            .to_string()
            .into_bytes()
        };
        let records_a = read_records("acme/orders", &parse_document(&document_named("order")))
            .expect("a real OBJECT_TYPE meaning always reads");
        let records_b = read_records(
            "acme/orders",
            &parse_document(&document_named("purchase_order")),
        )
        .expect("a real OBJECT_TYPE meaning always reads");
        assert_eq!(
            records_a, records_b,
            "renaming the kind while keeping the same meaning id must not change the record"
        );
    }

    /// `read_population`'s own "kind: resolves to {other}, not
    /// POPULATION" branch, the one `read_population` refusal that survives
    /// `validate_with_semantic_ir`'s gate -- `agent-ix-semantic-ir`'s own `population_schema`
    /// (`schema.rs`) checks a population's `kind` resolves to *some*
    /// constructs entry, never that its resolved meaning is specifically
    /// `POPULATION` -- unlike this same document's `extent`
    /// (`POPULATION_EXTENTS` is exactly `["closed", "open"]`, so a bad
    /// `extent` is always FCD's own refusal first) or a dangling `kind`
    /// (FCD's own "names no constructs entry" check, identical wording,
    /// fires first).
    #[trace("TC-146", "FR-056-AC-3")]
    #[test]
    fn refuses_a_population_kind_resolving_to_a_non_population_meaning() {
        let mut document = wire_envelope(
            "acme/orders",
            serde_json::json!([wire_construct(
                "acme/orders",
                "order",
                meaning::OBJECT_TYPE,
                serde_json::json!({}),
            )]),
            serde_json::json!([wire_type(
                "ix://acme/orders/Widget",
                serde_json::json!({"module": "acme/orders", "name": "order"}),
                serde_json::json!({"supertypes": [], "fields": [], "operations": []}),
            )]),
        );
        document["populations"] = serde_json::json!([{
            "identity": "ix://acme/orders/Fleet",
            "displayName": "Fleet",
            "kind": {"module": "acme/orders", "name": "order"},
            "members": [],
            "extent": "closed",
            "origin": {
                "generated": {
                    "generatorIdentity": "ix://acme/orders/Fleet",
                    "generatorVersion": "1.0.0",
                    "inputIdentities": ["ix://acme/orders/Fleet"],
                }
            },
        }]);
        let document = document.to_string().into_bytes();
        let refusals = read_records("acme/orders", &parse_document(&document)).expect_err(
            "a population's kind names a real constructs entry, but that entry's own \
             meaning is object-type, not population",
        );
        assert_eq!(
            refusals,
            vec![ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::IntakeMalformedDeclaration {
                    node: "ix://acme/orders/Fleet".to_owned(),
                    artifact: None,
                    span: None,
                    member: MemberPath::new(MemberRoot::PopulationDefinition).name("kind"),
                },
                detail: format!(
                    "$.populations[0]: kind: resolves to {:?}, not {:?}",
                    meaning::OBJECT_TYPE,
                    meaning::POPULATION
                ),
            }]
        );
    }

    /// `read_type_identity`'s own package-scoping check --
    /// `agent-ix-semantic-ir`'s `is_semantic_identity` (`diag.rs`) accepts
    /// any lowercase owner segment, never checking it against the
    /// document's own `package.identity`, so a type identity naming a
    /// different package's owner is schema-valid to FCD and reaches this
    /// reader's own check, distinct from `refuses_fcd_own_identity_form_as_malformed_declaration`'s
    /// same-package-wrong-segments case.
    #[trace("TC-145", "FR-056-AC-4")]
    #[test]
    fn refuses_a_type_identity_naming_a_different_package_as_malformed_declaration() {
        let document = wire_envelope(
            "acme/orders",
            serde_json::json!([wire_construct(
                "acme/orders",
                "order",
                meaning::OBJECT_TYPE,
                serde_json::json!({}),
            )]),
            serde_json::json!([wire_type(
                "ix://acme/other/Thing",
                serde_json::json!({"module": "acme/orders", "name": "order"}),
                serde_json::json!({}),
            )]),
        )
        .to_string()
        .into_bytes();
        let refusals = read_records("acme/orders", &parse_document(&document)).expect_err(
            "a type identity naming a different package's owner is not a node of acme/orders",
        );
        assert_eq!(
            refusals,
            vec![ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::IntakeMalformedDeclaration {
                    node: "ix://acme/other/Thing".to_owned(),
                    artifact: None,
                    span: None,
                    member: MemberPath::type_definition().name("identity"),
                },
                detail: "$.types[0]: identity: \"ix://acme/other/Thing\" is not \
                          ix://acme/orders/<artifact id>"
                    .to_owned(),
            }]
        );
    }

    /// `read_field_member`'s own member-identity-form check
    /// (`member_identity_name`, model-complete.md's Identity row): a field
    /// member's identity is exactly `<owner identity>/<member name>` --
    /// `agent-ix-semantic-ir`'s own `is_semantic_identity` (`diag.rs`)
    /// accepts any lowercase-owner, near-arbitrary-name identity string, so
    /// a field identity that swaps the required `/` for a `-` reads as
    /// schema-valid to FCD and reaches this reader's own check.
    #[trace("TC-145", "FR-056-AC-4")]
    #[test]
    fn refuses_a_member_identity_not_shaped_owner_slash_name() {
        let document = document_with_one_field(wire_field(
            "ix://acme/orders/Widget-other",
            "other",
            "ix://acme/orders/OtherType",
        ));
        let refusals = read_records("acme/orders", &parse_document(&document)).expect_err(
            "a field identity that is not exactly <owner identity>/<member name> is malformed",
        );
        assert_eq!(
            refusals,
            vec![ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::IntakeMalformedDeclaration {
                    node: "ix://acme/orders/Widget-other".to_owned(),
                    artifact: None,
                    span: None,
                    member: MemberPath::type_definition()
                        .name("fields")
                        .index(0)
                        .name("identity"),
                },
                detail: "$.types[0].fields[0]: identity: \"ix://acme/orders/Widget-other\" \
                          is not ix://acme/orders/Widget/<name>"
                    .to_owned(),
            }]
        );
    }

    /// `read_value_type_ref`'s own package-scoping check: a `typeRef`
    /// naming a different package's node (not `ix://filament/native/<Name>`,
    /// not `ix://<this field's own package>/<artifact id>`) is schema-valid
    /// to `agent-ix-semantic-ir` (it only requires the reference to resolve
    /// to *some* declared identity, `UNRESOLVED_TYPE_REF`), so this reaches
    /// this reader's own check, distinct from
    /// `refuses_a_type_identity_naming_a_different_package_as_malformed_declaration`'s
    /// same check over a type-definition node's own `identity` rather than
    /// a `typeRef`.
    #[trace("TC-145", "FR-056-AC-4")]
    #[test]
    fn refuses_a_foreign_package_type_ref_as_malformed_declaration() {
        let document = wire_envelope(
            "acme/orders",
            serde_json::json!([wire_construct(
                "acme/orders",
                "order",
                meaning::OBJECT_TYPE,
                serde_json::json!({}),
            )]),
            serde_json::json!([
                wire_type(
                    "ix://acme/orders/Widget",
                    serde_json::json!({"module": "acme/orders", "name": "order"}),
                    serde_json::json!({
                        "supertypes": [],
                        "fields": [wire_field(
                            "ix://acme/orders/Widget/other",
                            "other",
                            "ix://acme/other/Thing",
                        )],
                        "operations": [],
                    }),
                ),
                // Declared, so `agent-ix-semantic-ir`'s own resolution
                // succeeds -- this reaches this reader's own package-scoping
                // check on the `typeRef`, not FCD's `UNRESOLVED_TYPE_REF`.
                wire_type(
                    "ix://acme/other/Thing",
                    serde_json::json!({"module": "acme/orders", "name": "order"}),
                    serde_json::json!({"supertypes": [], "fields": [], "operations": []}),
                ),
            ]),
        )
        .to_string()
        .into_bytes();
        let refusals = read_records("acme/orders", &parse_document(&document)).expect_err(
            "a typeRef naming a different package's node is not this field's own package",
        );
        assert_eq!(
            refusals,
            vec![
                ModelRefusal {
                    code: Code::InvalidModelBinding,
                    cause: ModelRefusalCause::IntakeMalformedDeclaration {
                        node: "ix://acme/orders/Widget/other".to_owned(),
                        artifact: None,
                        span: None,
                        member: MemberPath::type_definition()
                            .name("fields")
                            .index(0)
                            .name("typeRef"),
                    },
                    detail: "$.types[0].fields[0]: typeRef: \"ix://acme/other/Thing\" is not \
                              ix://filament/native/<Name>, ix://filament/unit/<name> or ix://acme/orders/<artifact id>"
                        .to_owned(),
                },
                ModelRefusal {
                    code: Code::InvalidModelBinding,
                    cause: ModelRefusalCause::IntakeMalformedDeclaration {
                        node: "ix://acme/other/Thing".to_owned(),
                        artifact: None,
                        span: None,
                        member: MemberPath::type_definition().name("identity"),
                    },
                    detail: "$.types[1]: identity: \"ix://acme/other/Thing\" is not \
                              ix://acme/orders/<artifact id>"
                        .to_owned(),
                },
            ]
        );
    }

    /// `read_connection`'s own `sourceEnd`/`targetEnd` multiplicity
    /// requirement is stricter than `agent-ix-semantic-ir`'s own
    /// `connection_end` schema (`schema.rs`), which requires only `type`
    /// and treats `multiplicity` as optional -- so a connection end with no
    /// multiplicity at all is schema-valid to FCD and reaches this reader's
    /// own check.
    ///
    /// PR #200 review R2-4/R3-3: untagged, not re-traced -- this is
    /// `read_connection`'s own connection-end shape check, not AC-3's
    /// kind/meaning subject. `filament-specification`'s FR-152 does carry
    /// acceptance criteria for the systems binder's own multiplicity/
    /// direction/interface-type enforcement (FR-152-AC-4), but no
    /// `FR-152-AC` row exists in this repo's own matrices to tag against
    /// (FR-056-AC-8 cites FR-152 only end to end, not this connection-end
    /// wire-shape check), and FR-152-AC-4 covers the binder's own
    /// `check_connection` (`crate::model::systems`, verified by TC-197 in
    /// `filament-specification`), not this reader's wire-shape check. Same
    /// honest-untag choice as `resolves_a_known_native_type_ref`'s doc
    /// comment describes (F6).
    #[test]
    fn refuses_a_connection_end_with_no_multiplicity() {
        let document = wire_envelope(
            "acme/orders",
            serde_json::json!([
                wire_construct(
                    "acme/orders",
                    "order",
                    meaning::OBJECT_TYPE,
                    serde_json::json!({}),
                ),
                wire_construct(
                    "acme/orders",
                    "connection",
                    meaning::SYSTEMS_CONNECTION,
                    serde_json::json!({
                        "fields": "forbidden",
                        "flowDirection": "required",
                        "operations": "forbidden",
                        "sourceEnd": "required",
                        "targetEnd": "required",
                    }),
                ),
            ]),
            serde_json::json!([
                wire_type(
                    "ix://acme/orders/PumpOut",
                    serde_json::json!({"module": "acme/orders", "name": "order"}),
                    serde_json::json!({"supertypes": [], "fields": [], "operations": []}),
                ),
                wire_type(
                    "ix://acme/orders/TankIn",
                    serde_json::json!({"module": "acme/orders", "name": "order"}),
                    serde_json::json!({"supertypes": [], "fields": [], "operations": []}),
                ),
                wire_type(
                    "ix://acme/orders/Pipe",
                    serde_json::json!({"module": "acme/orders", "name": "connection"}),
                    serde_json::json!({
                        "sourceEnd": {"type": "ix://acme/orders/PumpOut"},
                        "targetEnd": {
                            "type": "ix://acme/orders/TankIn",
                            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                        },
                        "flowDirection": "source-to-target",
                    }),
                ),
            ]),
        )
        .to_string()
        .into_bytes();
        let refusals = read_records("acme/orders", &parse_document(&document)).expect_err(
            "a connection end with no multiplicity at all is stricter than \
             agent-ix-semantic-ir's own optional check",
        );
        assert_eq!(
            refusals,
            vec![ModelRefusal {
                code: Code::InvalidModelBinding,
                cause: ModelRefusalCause::IntakeMalformedDeclaration {
                    node: "ix://acme/orders/Pipe".to_owned(),
                    artifact: None,
                    span: None,
                    member: MemberPath::type_definition()
                        .name("sourceEnd")
                        .name("multiplicity"),
                },
                detail: "$.types[2]: sourceEnd.multiplicity: missing multiplicity".to_owned(),
            }]
        );
    }

    /// H3 (PR #200 review): `agent-ix-semantic-ir`'s own `expect_enum`
    /// restricts a real port's `direction` to `in`/`out`/`inout` before this
    /// reader ever sees a document, so this exact branch is unreachable
    /// through `read_records` today -- exercised here by calling
    /// `read_endpoint` directly, bypassing that schema gate, the same way
    /// `resolves_a_known_native_type_ref` calls `read_value_type_ref`
    /// directly. Before this test, an unrecognized
    /// value here panicked (`agent-ix-semantic-ir guarantees direction is
    /// in/out/inout when present, got {other:?}`) rather than refusing, so
    /// a future FCD pin widening this enum would abort the process instead
    /// of degrading to a refusal.
    #[test]
    fn refuses_an_unrecognized_port_direction_instead_of_panicking() {
        let node = serde_json::json!({
            "owner": "ix://acme/orders/SysPump",
            "interfaceType": "ix://acme/orders/Flow",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
            "direction": "sideways",
        });
        let ctx = NodeCtx::new(&node, "$.types[0]");
        let refusal = read_endpoint("acme/orders", &ctx, "ix://acme/orders/PumpOut")
            .expect_err("an unrecognized direction refuses rather than panicking");
        assert!(
            refusal.detail.contains("sideways")
                && refusal
                    .detail
                    .contains("is not a direction this reader recognizes"),
            "{}",
            refusal.detail
        );
    }

    /// H3 (PR #200 review): same reasoning as
    /// [`refuses_an_unrecognized_port_direction_instead_of_panicking`], for
    /// [`read_connection`]'s `flowDirection`. Before this test, an
    /// unrecognized value here panicked rather than refusing.
    #[test]
    fn refuses_an_unrecognized_connection_flow_direction_instead_of_panicking() {
        let node = serde_json::json!({
            "sourceEnd": {
                "type": "ix://acme/orders/PumpOut",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            },
            "targetEnd": {
                "type": "ix://acme/orders/TankIn",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            },
            "flowDirection": "sideways",
        });
        let ctx = NodeCtx::new(&node, "$.types[0]");
        let refusal = read_connection("acme/orders", &ctx, "ix://acme/orders/Pipe")
            .expect_err("an unrecognized flowDirection refuses rather than panicking");
        assert!(
            refusal.detail.contains("sideways")
                && refusal
                    .detail
                    .contains("is not a direction this reader recognizes"),
            "{}",
            refusal.detail
        );
    }

    /// H3 (PR #200 review): same reasoning, for [`read_population`]'s
    /// `extent`. Before this test, an unrecognized value here panicked
    /// rather than refusing.
    #[test]
    fn refuses_an_unrecognized_population_extent_instead_of_panicking() {
        let node = serde_json::json!({
            "kind": {"module": "acme/orders", "name": "population"},
            "members": [],
            "extent": "sideways",
        });
        let ctx = NodeCtx::new(&node, "$.populations[0]");
        let mut meanings = HashMap::new();
        meanings.insert(
            ("acme/orders".to_owned(), "population".to_owned()),
            meaning::POPULATION.to_owned(),
        );
        let refusal = read_population("acme/orders", &ctx, "ix://acme/orders/AllPumps", &meanings)
            .expect_err("an unrecognized extent refuses rather than panicking");
        assert!(
            refusal.detail.contains("sideways")
                && refusal
                    .detail
                    .contains("closed/open, the only extents this reader recognizes"),
            "{}",
            refusal.detail
        );
    }

    /// A `field`'s own `presence` beyond `identity`/`typeRef`/`multiplicity`,
    /// filled with schema-valid stand-ins, so [`read_field_member`] reaches
    /// its own `presence` check.
    fn field_with_presence(presence: Option<Value>) -> Value {
        let mut field = serde_json::json!({
            "identity": "ix://acme/orders/Widget/code",
            "name": "code",
            "typeRef": "ix://filament/native/Integer",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
        });
        if let (Some(object), Some(presence)) = (field.as_object_mut(), presence) {
            object.insert("presence".to_owned(), presence);
        }
        field
    }

    /// Every refusal here goes through [`NodeCtx::malformed`], so all three
    /// carry `invalid_model_binding`/`IntakeMalformedDeclaration`
    /// (FR-056-AC-10) -- the same shape as every other malformed field
    /// value, distinguished by `detail`.
    #[trace("TC-443", "FR-056-AC-10")]
    #[test]
    fn refuses_an_unrecognized_presence_value() {
        let field = field_with_presence(Some(serde_json::json!("sometimes")));
        let refusal = read_field_member(
            "acme/orders",
            "ix://acme/orders/Widget",
            &field,
            "$.types[0].fields[0]",
            0,
        )
        .expect_err("an unrecognized presence value refuses rather than admitting it");
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        assert!(matches!(
            refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { .. }
        ));
        assert!(
            refusal.detail.contains("sometimes")
                && refusal.detail.contains(
                    "is not required/optional, the only presences this reader recognizes"
                ),
            "{}",
            refusal.detail
        );
    }

    #[trace("TC-443", "FR-056-AC-10")]
    #[test]
    fn refuses_a_missing_presence_value() {
        let field = field_with_presence(None);
        let refusal = read_field_member(
            "acme/orders",
            "ix://acme/orders/Widget",
            &field,
            "$.types[0].fields[0]",
            0,
        )
        .expect_err("a missing presence refuses rather than admitting it");
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        assert!(matches!(
            refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { .. }
        ));
        assert!(
            refusal.detail.contains("presence: missing or not a string"),
            "{}",
            refusal.detail
        );
    }

    #[trace("TC-443", "FR-056-AC-10")]
    #[test]
    fn refuses_a_non_string_presence_value() {
        let field = field_with_presence(Some(serde_json::json!(true)));
        let refusal = read_field_member(
            "acme/orders",
            "ix://acme/orders/Widget",
            &field,
            "$.types[0].fields[0]",
            0,
        )
        .expect_err("a non-string presence refuses rather than admitting it");
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        assert!(matches!(
            refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { .. }
        ));
        assert!(
            refusal.detail.contains("presence: missing or not a string"),
            "{}",
            refusal.detail
        );
    }

    /// PR #200 review R2-4/R3-3: untagged, not re-traced -- see
    /// `resolves_a_known_native_type_ref`'s own doc comment (no local
    /// FR-151-AC/FR-152-AC row exists to tag against). This one drives
    /// `read_records` end to end rather than `read_value_type_ref` directly,
    /// but its subject is still typeRef resolution, not AC-1's per-node
    /// declaration production.
    #[test]
    fn resolves_a_package_type_ref_to_a_node_of_the_package() {
        let document = document_with_one_field(wire_field(
            "ix://acme/orders/Widget/other",
            "other",
            "ix://acme/orders/OtherType",
        ));
        let records = read_records("acme/orders", &parse_document(&document))
            .expect("a typeRef naming a node of the field's own package reads");
        let field = records
            .iter()
            .find_map(|record| match record {
                DomainPackageRecord::FieldMember(field) => Some(field),
                _ => None,
            })
            .expect("the document declares exactly one field member");
        assert_eq!(
            field.value_type,
            ValueTypeRef::Package(DeclarationKey {
                package: "acme/orders".to_owned(),
                node: "ix://acme/orders/OtherType".to_owned(),
            }),
            "a package-scoped typeRef resolves under the field's own package, \
             exactly as its own identity string names"
        );
    }

    // Every shape the per-node reader once `expect`ed from the
    // pinned `agent-ix-semantic-ir` validator now refuses instead. Each test
    // below breaks one of those shapes in an otherwise clean document and
    // checks two layers. Through `read_records`, the validator or the reader
    // refuses with the stable `invalid_model_binding`/`malformed-declaration`
    // code and nothing panics. Through `read_nodes` alone, which is what a
    // pin bump that drops the validator's guarantee would leave, the reader's
    // own refusal names the node and the broken member.

    /// One object type (`Widget`) and one population (`Fleet`) of it, every
    /// member the validator requires present, reading clean.
    fn reader_base_document() -> Value {
        let mut document = wire_envelope(
            "acme/orders",
            serde_json::json!([
                wire_construct(
                    "acme/orders",
                    "order",
                    meaning::OBJECT_TYPE,
                    serde_json::json!({}),
                ),
                wire_construct(
                    "acme/orders",
                    "fleet",
                    meaning::POPULATION,
                    serde_json::json!({}),
                ),
            ]),
            serde_json::json!([wire_type(
                "ix://acme/orders/Widget",
                serde_json::json!({"module": "acme/orders", "name": "order"}),
                serde_json::json!({"supertypes": [], "fields": [], "operations": []}),
            )]),
        );
        document["populations"] = serde_json::json!([{
            "identity": "ix://acme/orders/Fleet",
            "displayName": "Fleet",
            "kind": {"module": "acme/orders", "name": "fleet"},
            "members": ["ix://acme/orders/Widget"],
            "extent": "closed",
            "origin": {
                "generated": {
                    "generatorIdentity": "ix://acme/orders/Fleet",
                    "generatorVersion": "1.0.0",
                    "inputIdentities": ["ix://acme/orders/Fleet"],
                }
            },
        }]);
        document
    }

    /// Breaks `reader_base_document` with `mutate`, then checks both layers
    /// (see the comment above `reader_base_document`).
    fn assert_refuses_without_panicking(mutate: impl FnOnce(&mut Value), expected: ModelRefusal) {
        let mut document = reader_base_document();
        mutate(&mut document);
        let package = parse_document(document.to_string().as_bytes());
        let refusals = read_records("acme/orders", &package)
            .expect_err("the broken shape refuses through read_records");
        assert!(!refusals.is_empty());
        for refusal in &refusals {
            assert_eq!(refusal.code, Code::InvalidModelBinding, "{refusal:?}");
            assert!(
                matches!(
                    refusal.cause,
                    ModelRefusalCause::IntakeMalformedDeclaration { .. }
                ),
                "{refusal:?}"
            );
        }
        assert_eq!(
            read_nodes("acme/orders", package.tree()),
            Err(vec![expected])
        );
    }

    /// The spec's spelling of the member a semantic-IR pointer names; a
    /// pointer outside types/populations/constructs names its member under
    /// the package document, never the bare root.
    #[test]
    fn a_semantic_ir_pointer_maps_to_its_member_path() {
        for (pointer, spelling) in [
            ("/ir/types/3/fields/0", "TypeDefinition.fields[0]"),
            (
                "/ir/types/3/identity_fields",
                "TypeDefinition.identityFields",
            ),
            (
                "/ir/populations/1/members/0",
                "PopulationDefinition.members[0]",
            ),
            ("/ir/constructs/2/construct/meaning", "constructs[].meaning"),
            ("/ir/constructs/2/kind/name", "constructs[].kind.name"),
            ("/ir/package/identity", "$.package.identity"),
            ("/ir", "$"),
            ("", "$"),
            ("/ir/types/3/operations/1/pre/0", "Operation.pre[0]"),
            (
                "/ir/types/3/operations/1/post/2/text",
                "Operation.post[2].text",
            ),
            (
                "/ir/types/3/operations/1/params/0",
                "TypeDefinition.operations[1].params[0]",
            ),
            ("/ir/unmapped", "$.unmapped"),
        ] {
            assert_eq!(
                semantic_member_path(pointer),
                spelling.parse().expect("a well-formed member path"),
                "{pointer}"
            );
        }
    }

    /// The expected reader refusal for a generated-origin node (no artifact,
    /// no span) at the spec's spelling of `member`.
    fn malformed(node: &str, member: &str, detail: &str) -> ModelRefusal {
        malformed_declaration(
            node.to_owned(),
            None,
            None,
            member.parse().expect("a well-formed member path"),
            detail.to_owned(),
        )
    }

    #[trace("TC-145", "FR-056-AC-1")]
    #[test]
    fn reader_base_document_reads_clean() {
        let package = parse_document(reader_base_document().to_string().as_bytes());
        let records = read_records("acme/orders", &package)
            .expect("the base document the refusal tests break reads clean");
        assert_eq!(records.len(), 2, "one object type and one population");
    }

    /// Was `identity_keys`'s `expect("... identity_list items are strings")`.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_non_string_identity_list_item() {
        assert_refuses_without_panicking(
            |document| document["types"][0]["supertypes"] = serde_json::json!([7]),
            malformed(
                "ix://acme/orders/Widget",
                "TypeDefinition.supertypes[0]",
                "$.types[0]: supertypes[0]: not a string",
            ),
        );
    }

    /// Was `read_object_type`'s `expect("... abstract is a boolean when present")`.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_non_boolean_abstract_in_the_reader() {
        assert_refuses_without_panicking(
            |document| document["types"][0]["abstract"] = serde_json::json!("yes"),
            malformed(
                "ix://acme/orders/Widget",
                "TypeDefinition.abstract",
                "$.types[0]: abstract: not a boolean",
            ),
        );
    }

    /// Was `read_population`'s `expect("... kind is present on a population")`.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_population_with_no_kind() {
        assert_refuses_without_panicking(
            |document| {
                document["populations"][0]
                    .as_object_mut()
                    .expect("the base population is an object")
                    .remove("kind");
            },
            malformed(
                "ix://acme/orders/Fleet",
                "PopulationDefinition.kind",
                "$.populations[0]: kind: missing",
            ),
        );
    }

    /// Was `read_population`'s `expect("... kind.module is a string")`.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_population_kind_module_that_is_not_a_string() {
        assert_refuses_without_panicking(
            |document| document["populations"][0]["kind"]["module"] = serde_json::json!(7),
            malformed(
                "ix://acme/orders/Fleet",
                "PopulationDefinition.kind.module",
                "$.populations[0]: kind.module: missing or not a string",
            ),
        );
    }

    /// Was `read_population`'s `expect("... kind.name is a string")`.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_population_kind_name_that_is_not_a_string() {
        assert_refuses_without_panicking(
            |document| document["populations"][0]["kind"]["name"] = serde_json::json!(7),
            malformed(
                "ix://acme/orders/Fleet",
                "PopulationDefinition.kind.name",
                "$.populations[0]: kind.name: missing or not a string",
            ),
        );
    }

    /// Was `meaning_index`'s `expect("... constructs is present and an array")`.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_document_with_no_constructs_array() {
        assert_refuses_without_panicking(
            |document| document["constructs"] = serde_json::json!({}),
            malformed(
                "$",
                "$.constructs",
                "$: constructs: missing or not an array",
            ),
        );
    }

    /// Was `meaning_index`'s `expect("... kind is present on a constructs entry")`.
    #[trace("TC-146", "FR-056-AC-3")]
    #[test]
    fn refuses_a_constructs_entry_with_no_kind() {
        assert_refuses_without_panicking(
            |document| {
                document["constructs"][0]
                    .as_object_mut()
                    .expect("the base constructs entry is an object")
                    .remove("kind");
            },
            malformed(
                "$.constructs[0]",
                "constructs[].kind",
                "$.constructs[0]: kind: missing",
            ),
        );
    }

    /// Was `meaning_index`'s `expect("... kind.module is a string")`.
    #[trace("TC-146", "FR-056-AC-3")]
    #[test]
    fn refuses_a_constructs_kind_module_that_is_not_a_string() {
        assert_refuses_without_panicking(
            |document| document["constructs"][0]["kind"]["module"] = serde_json::json!(7),
            malformed(
                "$.constructs[0]",
                "constructs[].kind.module",
                "$.constructs[0]: kind.module: missing or not a string",
            ),
        );
    }

    /// Was `meaning_index`'s `expect("... kind.name is a string")`.
    #[trace("TC-146", "FR-056-AC-3")]
    #[test]
    fn refuses_a_constructs_kind_name_that_is_not_a_string() {
        assert_refuses_without_panicking(
            |document| document["constructs"][0]["kind"]["name"] = serde_json::json!(7),
            malformed(
                "$.constructs[0]",
                "constructs[].kind.name",
                "$.constructs[0]: kind.name: missing or not a string",
            ),
        );
    }

    /// Was `meaning_index`'s `expect("... construct.meaning is a string")`.
    #[trace("TC-146", "FR-056-AC-3")]
    #[test]
    fn refuses_a_construct_with_no_meaning_string() {
        assert_refuses_without_panicking(
            |document| document["constructs"][0]["construct"]["meaning"] = serde_json::json!(7),
            malformed(
                "$.constructs[0]",
                "constructs[].meaning",
                "$.constructs[0]: construct.meaning: missing or not a string",
            ),
        );
    }

    /// Was `read_records`'s `expect("... types is present and an array")`.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_document_with_no_types_array() {
        assert_refuses_without_panicking(
            |document| {
                document
                    .as_object_mut()
                    .expect("the base document is an object")
                    .remove("types");
            },
            malformed("$", "$.types", "$: types: missing or not an array"),
        );
    }

    /// Was `read_records`'s `expect("... populations is an array when present")`.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_populations_member_that_is_not_an_array() {
        assert_refuses_without_panicking(
            |document| document["populations"] = serde_json::json!({}),
            malformed("$", "$.populations", "$: populations: not an array"),
        );
    }

    /// Was `read_records`'s re-parse `expect("validate_with_semantic_ir
    /// already confirmed these bytes parse as JSON ...")`. The two parsers
    /// disagreed on a number serde_json cannot represent: the validator's
    /// former reader accepted `1e400`, and the re-parse panicked on it. The
    /// current FCD reader rejects its non-finite binary64 value; FSL still
    /// refuses it at its own boundary with `noncanonical_wire`, pointer and
    /// lexeme.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_number_serde_json_cannot_represent_at_the_one_parse() {
        let text = reader_base_document().to_string().replacen(
            "\"extent\":\"closed\"",
            "\"extent\":\"closed\",\"weight\":1e400",
            1,
        );
        assert!(
            text.contains("1e400"),
            "the out-of-range number is in the document"
        );
        assert!(
            agent_ix_semantic_ir::json::parse(&text).is_err(),
            "FCD refuses a number outside the finite binary64 domain"
        );
        let refusal =
            PackageDocument::parse(text.as_bytes(), fsl_foundation::IntakeLimits::default())
                .unwrap_err();
        assert_eq!(refusal.code, Code::NoncanonicalWire);
        assert!(
            matches!(
                &refusal.cause,
                ModelRefusalCause::NoncanonicalNumber {
                    inexact: Inexact::Integer,
                    document_pointer,
                } if document_pointer.as_str().ends_with("/weight")
            ),
            "{refusal:?}"
        );
    }

    /// A number with no finite double refuses at the one parse
    /// `noncanonical_wire`, decided from its lexeme: a whole value beyond
    /// ±2^53, exponent and decimal forms included, is `inexact-integer`;
    /// the underflow `1e-400` is `inexact-number`. Each carries its pointer
    /// at the top level and nested, and none refuses as malformed.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_number_with_no_finite_double_by_its_lexeme() {
        for number in ["1e400", "-1e400", "1.5E+400", "0.1e401", "123e1000000000"] {
            assert_noncanonical(
                &document_with_count(number),
                Inexact::Integer,
                "/package/count",
                number,
            );
            assert_noncanonical(number, Inexact::Integer, "", number);
        }
        for number in ["1e-400", "-1e-400"] {
            assert_noncanonical(
                &document_with_count(number),
                Inexact::Number,
                "/package/count",
                number,
            );
            assert_noncanonical(number, Inexact::Number, "", number);
        }
        assert_noncanonical(
            r#"{"a/b":[0,{"c~d":-1e400}],"z":1e-400}"#,
            Inexact::Integer,
            "/a~1b/1/c~0d",
            "-1e400",
        );
        // Overflow with a fraction is not whole; with a negative exponent that
        // brings it back to a whole 1e399 it is.
        let wide = format!("1{}.5", "0".repeat(400));
        assert_noncanonical(
            &document_with_count(&wide),
            Inexact::Number,
            "/package/count",
            &wide,
        );
        let wide_whole = format!("1{}e-1", "0".repeat(400));
        assert_noncanonical(
            &document_with_count(&wide_whole),
            Inexact::Integer,
            "/package/count",
            &wide_whole,
        );
        // The first reader fault decides: the number is reached before the
        // repeated name is detected at object close, and before the
        // truncation; a repeated name followed by an underflow is the
        // reader's malformed refusal.
        assert_noncanonical(
            r#"{"a":1,"a":2,"n":1e400}"#,
            Inexact::Integer,
            "/n",
            "1e400",
        );
        assert_noncanonical("[1e400", Inexact::Integer, "/0", "1e400");
        let repeated = PackageDocument::parse(
            br#"{"a":1,"a":2,"n":1e-400}"#,
            fsl_foundation::IntakeLimits::default(),
        )
        .unwrap_err();
        assert!(
            matches!(
                repeated.cause,
                ModelRefusalCause::IntakeMalformedDeclaration { .. }
            ),
            "{repeated:?}"
        );
        // The reader refuses the out-of-range number before any tree exists
        // to walk, so it is named ahead of an earlier inexact number.
        assert_noncanonical(r#"{"x":[1e-400,1e400]}"#, Inexact::Integer, "/x/1", "1e400");
    }

    /// Package input refuses a number with no finite double
    /// `noncanonical_wire` at its pointer.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn package_input_refuses_a_number_with_no_finite_double() {
        for (text, inexact, pointer) in [
            (
                document_with_count("1e400"),
                Inexact::Integer,
                "/package/count",
            ),
            (
                document_with_count("-1e-400"),
                Inexact::Number,
                "/package/count",
            ),
        ] {
            let refusal = package_input([text.as_bytes()]).unwrap_err();
            assert_eq!(refusal.code, Code::NoncanonicalWire, "{text}");
            assert_eq!(
                refusal.cause,
                ModelRefusalCause::NoncanonicalNumber {
                    inexact,
                    document_pointer: pointer.parse().unwrap(),
                },
                "{text}"
            );
        }
    }

    /// A document nested past serde_json's default recursion limit (128)
    /// admits, which the old `serde_json::from_slice` in `admit` could not
    /// parse.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn admits_a_deeply_nested_document() {
        let mut nested = serde_json::json!(0);
        for _ in 0..150 {
            nested = serde_json::json!([nested]);
        }
        let document = serde_json::json!({
            "package": {"identity": "acme/orders", "version": "1"},
            "payload": nested,
        });
        let padded = format!("  {document}  ").into_bytes();
        assert!(serde_json::from_slice::<Value>(&padded).is_err());
        let map = supplied(&[&padded]);
        let (package_ref, admitted) =
            admit("acme/orders", &map, fsl_foundation::IntakeLimits::default())
                .expect("a deeply nested document admits");
        assert_eq!(package_ref.identity, "acme/orders");
        assert_eq!(admitted.tree(), &document);
    }

    // PR #379 review F1: a lone UTF-16 surrogate escape refuses at the one
    // parse. The reader would replace it with U+FFFD, so without this check
    // `"\ud800"`, `"\udc00"` and `"�"` would read as one tree and admit
    // as one document.

    /// `text` refuses at the one parse as a lone surrogate at the offset of
    /// `escape`'s first occurrence.
    fn assert_lone_surrogate_refused(text: &str, escape: &str) {
        let offset = text.find(escape).expect("the escape is in the text");
        assert_eq!(
            PackageDocument::parse(text.as_bytes(), fsl_foundation::IntakeLimits::default())
                .unwrap_err(),
            malformed_declaration(
                "$".to_owned(),
                None,
                None,
                MemberPath::new(MemberRoot::Package),
                format!(
                    "package document is malformed JSON at byte {offset}: lone surrogate escape"
                ),
            ),
            "{text}"
        );
    }

    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_lone_high_surrogate_escape() {
        assert_lone_surrogate_refused(r#"{"s":"\ud800"}"#, r"\ud800");
        assert_lone_surrogate_refused(r#"{"s":"a\uD800b"}"#, r"\uD800");
        // Followed by an escape that is not a low surrogate.
        assert_lone_surrogate_refused(r#"{"s":"\ud800A"}"#, r"\ud800");
        // Followed by a second high surrogate.
        assert_lone_surrogate_refused(r#"{"s":"\ud800𐀀"}"#, r"\ud800");
        // In a member name.
        assert_lone_surrogate_refused(r#"{"\udbff":1}"#, r"\udbff");
    }

    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_lone_low_surrogate_escape() {
        assert_lone_surrogate_refused(r#"{"s":"\udc00"}"#, r"\udc00");
        assert_lone_surrogate_refused(r#"["ok", "\uDFFF"]"#, r"\uDFFF");
    }

    /// TC-730 step 3: on a thread with a 512 KiB stack, a package document
    /// holding `"\udc00"` in a string is refused
    /// `invalid_model_binding`/`malformed-declaration` at `$`, carrying the
    /// escape's byte offset from the shared reader.
    #[trace("TC-730", "FR-260-AC-2")]
    #[test]
    fn tc_730_a_lone_low_surrogate_refuses_at_its_byte_offset() {
        let text = r#"{"package":{"identity":"acme/orders","version":"1"},"s":"a\udc00"}"#;
        let offset = text.find(r"\udc00").expect("the escape is in the text");
        let refusal = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(move || {
                PackageDocument::parse(text.as_bytes(), fsl_foundation::IntakeLimits::default())
            })
            .expect("the test thread spawns")
            .join()
            .expect("the parse does not panic")
            .unwrap_err();
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        assert_eq!(
            refusal,
            malformed_declaration(
                "$".to_owned(),
                None,
                None,
                MemberPath::new(MemberRoot::Package),
                format!(
                    "package document is malformed JSON at byte {offset}: lone surrogate escape"
                ),
            )
        );
    }

    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn refuses_a_reversed_surrogate_pair() {
        assert_lone_surrogate_refused(r#"{"s":"\ude00\ud83d"}"#, r"\ude00");
    }

    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn admits_a_valid_surrogate_pair_and_an_escaped_backslash_before_u() {
        for text in [
            r#"{"s":"😀"}"#,
            r#"{"s":"😀 and 𐀀"}"#,
            // `\\` is one escaped backslash; the `ud800` after it is text.
            r#"{"s":"\\ud800"}"#,
            r#"{"s":"\"😀\""}"#,
        ] {
            let document =
                PackageDocument::parse(text.as_bytes(), fsl_foundation::IntakeLimits::default())
                    .unwrap_or_else(|refusal| panic!("{text} refused: {refusal:?}"));
            assert_eq!(
                document.tree(),
                &serde_json::from_str::<Value>(text).unwrap(),
                "{text}"
            );
        }
    }

    // PR #379 review F2: a document over a parse limit refuses naming the limit.

    /// `depth` arrays nested around `inner`.
    fn nested_arrays(depth: usize, inner: &str) -> String {
        format!("{}{inner}{}", "[".repeat(depth), "]".repeat(depth))
    }

    /// FR-260-AC-5: intake has no depth limit. A document nested
    /// 100,000 deep reads, digests and drops on a
    /// 512 KiB thread; it is judged on its content, never refused as a depth.
    #[trace("TC-730", "FR-260-AC-5")]
    #[test]
    fn a_package_document_nested_100000_deep_is_read_not_refused_as_a_depth() {
        on_a_small_stack(|| {
            let depth = 100_000;
            let text = format!(
                r#"{{"package":{{"identity":"acme/orders","version":"1"}},"payload":{}0{}}}"#,
                "[".repeat(depth),
                "]".repeat(depth)
            );
            let document =
                PackageDocument::parse(text.as_bytes(), fsl_foundation::IntakeLimits::default())
                    .expect("a deep document reads");
            drop(document);
        });
    }

    #[trace("FR-056-AC-2", "NFR-141-AC-5", "NFR-141-AC-30")]
    #[test]
    fn admission_releases_source_json_and_keeps_owned_validation_and_read_index() {
        let bytes = reader_base_document().to_string().into_bytes();
        let packages = supplied(&[&bytes]);
        let (selection, document) = admit(
            "acme/orders",
            &packages,
            fsl_foundation::IntakeLimits::default(),
        )
        .expect("the valid package is admitted");

        assert!(document.semantic.is_some());
        assert_eq!(document.semantic_validation, Ok(()));
        assert_eq!(packages.parse_count(), 1);
        let cache = packages
            .parsed
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let cached = cache
            .get("acme/orders")
            .expect("the request cache retains the admitted document");
        assert!(cached.bundle.is_none());
        let cached_document = cached
            .document
            .as_ref()
            .expect("the request cache owns the admitted document");
        assert!(Arc::ptr_eq(cached_document, &document));
        let cached_document = Arc::downgrade(cached_document);
        drop(cache);

        assert_eq!(validate_with_semantic_ir(&document), Ok(()));
        assert!(read_records(&selection.identity, &document).is_ok());
        drop(document);
        assert!(
            cached_document.upgrade().is_some(),
            "the request cache retains the document after admission finishes"
        );
        drop(packages);
        assert!(
            cached_document.upgrade().is_none(),
            "dropping the request cache releases the document"
        );
    }

    /// FR-260-AC-4 (FR-056-AC-2): a document one byte over `intake.input_bytes`
    /// at bound `B` refuses naming the limit, `B`, `B + 1` and the setting;
    /// raised to `B + 1` through the builder and through the settings
    /// operation, the same document is judged on its content.
    #[trace("TC-145", "FR-056-AC-2")]
    #[trace("TC-732", "FR-260-AC-4")]
    #[test]
    fn refuses_an_oversize_document_as_a_size_limit() {
        use fsl_foundation::SettingLimits;
        let head = r#"{"package":{"identity":"acme/orders","version":"1"},"pad":""#;
        let tail = r#""}"#;
        let bound = 4096_u64;
        let pad = bound as usize + 1 - head.len() - tail.len();
        let bytes = format!("{head}{}{tail}", "x".repeat(pad)).into_bytes();
        assert_eq!(bytes.len() as u64, bound + 1);
        let map = supplied(&[&bytes]);
        let at_bound = IntakeLimits::default().with_input_bytes(bound);
        let refusal = admit("acme/orders", &map, at_bound).unwrap_err();
        assert_eq!(
            refusal,
            ModelRefusal {
                code: Code::ResourceExhausted,
                cause: ModelRefusalCause::IntakeLimitExceeded {
                    limit: IntakeLimit::InputBytes,
                    bound,
                    actual: bound + 1,
                },
                detail: format!("package document exceeds intake's input_bytes limit of {bound}"),
            }
        );
        let outcome = refusal.cause.denial().expect("a caller-budget denial");
        assert_eq!(outcome.setting(), fsl_foundation::Setting::IntakeInputBytes);
        assert_eq!(outcome.limit(), bound);
        assert_eq!(outcome.actual(), u128::from(bound) + 1);
        // Raised through the builder: judged on its content, not the size.
        let raised = at_bound.with_input_bytes(bound + 1);
        assert!(admit("acme/orders", &map, raised).is_ok());
        // Raised through the settings operation.
        let mut operated = at_bound;
        let operand = format!("intake.input_bytes={}", bound + 1);
        for (setting, value) in fsl_foundation::setting::parse_operands([operand.as_str()]).unwrap()
        {
            let fsl_foundation::SettingName::Stage(setting) = setting else {
                panic!("intake.input_bytes is a stage setting");
            };
            assert!(operated.set_bound(setting, value));
        }
        assert_eq!(operated, raised);
        assert!(admit("acme/orders", &map, operated).is_ok());
    }

    /// PR #379 review F4: the tree the one parse derives, and the digest it
    /// takes, equal what `serde_json::from_slice` reads from the same bytes
    /// and the RFC 8785 digest of that value, for numbers at every edge
    /// where serde_json's read is exact and every string escape (a non-whole
    /// number's double is the digest's:
    /// `a_non_whole_number_in_the_tree_is_the_digests_double`). A number with no exact RFC 8785 spelling is
    /// refused instead (`refuses_a_whole_number_beyond_2_53_at_its_pointer`,
    /// `refuses_a_number_that_is_not_its_doubles_shortest_text`).
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn the_one_parse_reads_what_serde_json_reads() {
        let cases = [
            // Numbers.
            "0",
            "-0",
            "-0.0",
            "1.0",
            "0.1",
            "1e2",
            "1E+2",
            "9007199254740992",
            "-9007199254740992",
            "9.007199254740992e15",
            "5e-324",
            "2.5",
            r#"[0, -0, 1.5, -2, 3e-7, -1E-2]"#,
            // Out of range for both: refused, never a different value.
            "1e400",
            "-1e400",
            // Every string escape, and surrogate pairs.
            r#""\" \\ \/ \b \f \n \r \t""#,
            r#""\u0000 \u001f \u007f é € ￿ �""#,
            r#""😀 𝄞 􏿿 𐀀""#,
            r#""é 😀 raw""#,
            r#"{"k\"ey":"v\\al","\/":"\n"}"#,
        ];
        for text in cases {
            let expected = serde_json::from_slice::<Value>(text.as_bytes());
            match (
                PackageDocument::parse(text.as_bytes(), fsl_foundation::IntakeLimits::default()),
                expected,
            ) {
                (Ok(document), Ok(expected)) => {
                    assert_eq!(document.tree(), &expected, "{text}");
                }
                (Err(_), Err(_)) => assert!(text.ends_with("1e400"), "{text}: both refused"),
                (parsed, expected) => {
                    panic!("{text}: the one parse gave {parsed:?}, serde_json gave {expected:?}")
                }
            }
        }
    }

    /// A non-whole number in the tree is the correctly rounded double of its
    /// text, even where serde_json's own float parse is one unit in the last
    /// place off.
    #[trace("TC-145", "FR-056-AC-15")]
    #[test]
    fn a_non_whole_number_in_the_tree_is_its_texts_double() {
        for text in ["1.5e-300", "0.1", "2.5", "-3e-7"] {
            let document =
                PackageDocument::parse(text.as_bytes(), fsl_foundation::IntakeLimits::default())
                    .unwrap();
            let expected: f64 = text.parse().unwrap();
            assert_eq!(document.tree().as_f64(), Some(expected), "{text}");
        }
    }

    /// A package document holding `number` at `/package/count`, beside the
    /// package's own identity and version.
    fn document_with_count(number: &str) -> String {
        format!(r#"{{"package":{{"identity":"acme/orders","version":"1","count":{number}}}}}"#)
    }

    /// `text` refuses at the one parse `noncanonical_wire` with cause
    /// `inexact` and `document_pointer` `pointer`, naming `number`.
    fn assert_noncanonical(text: &str, inexact: Inexact, pointer: &str, number: &str) {
        let refusal =
            PackageDocument::parse(text.as_bytes(), fsl_foundation::IntakeLimits::default())
                .unwrap_err();
        assert_eq!(
            refusal,
            noncanonical_number(pointer.parse().unwrap(), inexact, number),
            "{text}"
        );
        assert_eq!(refusal.code, Code::NoncanonicalWire, "{text}");
        assert_eq!(
            refusal.cause.catalog_code(),
            filament_semantic_value::catalog::CatalogCode::new(
                "noncanonical_wire",
                inexact.as_str()
            ),
            "{text}"
        );
        assert_eq!(
            refusal.cause,
            ModelRefusalCause::NoncanonicalNumber {
                inexact,
                document_pointer: pointer.parse().unwrap(),
            },
            "{text}"
        );
    }

    /// A number denoting a whole value beyond ±2^53 refuses at the one parse
    /// `noncanonical_wire`/`inexact-integer` carrying its RFC 6901 pointer,
    /// however it is spelled: past `u64`, as an exponent, as a decimal, or
    /// just past 2^53. A member name holding `/` or `~` is escaped in the
    /// pointer, an element is named by its index, a bare number is the
    /// whole document, and of two such numbers the first in document order
    /// is named.
    #[trace("TC-145", "FR-056-AC-13")]
    #[test]
    fn refuses_a_whole_number_beyond_2_53_at_its_pointer() {
        for number in [
            "18446744073709551616",
            "-18446744073709551616",
            "1e20",
            "9.007199254740993e15",
            "9007199254740993",
            "-9007199254740993",
            "9007199254740993.0",
            "0.9007199254740993E+16",
            "18446744073709551615",
            "-9223372036854775809",
            "123456789012345678901234567890",
            "1.7976931348623157e308",
        ] {
            assert_noncanonical(
                &document_with_count(number),
                Inexact::Integer,
                "/package/count",
                number,
            );
        }
        for (text, number, pointer) in [
            (
                r#"{"a/b":[{"c~d":1e20}],"package":{}}"#,
                "1e20",
                "/a~1b/0/c~0d",
            ),
            (
                r#"{"b":9007199254740993,"a":[18446744073709551616]}"#,
                "9007199254740993",
                "/b",
            ),
            (
                r#"[0,9007199254740992,[1,-9007199254740993]]"#,
                "-9007199254740993",
                "/2/1",
            ),
            (
                "123456789012345678901234567890",
                "123456789012345678901234567890",
                "",
            ),
        ] {
            assert_noncanonical(text, Inexact::Integer, pointer, number);
        }
    }

    /// A number whose exact value is not the exact value of its nearest
    /// double's shortest round-trip text refuses at the one parse
    /// `noncanonical_wire`/`inexact-number` carrying its pointer: a
    /// non-whole value beyond 2^53, a decimal with more digits than its
    /// double, and a literal that underflows to zero. A number that fits
    /// both causes refuses `inexact-integer`: `9007199254740993` is also not
    /// its double's shortest text (`9007199254740992`), and `1e20` is
    /// exactly a double yet whole beyond 2^53. The first inexact number in
    /// document order is named, whichever cause it has.
    #[trace("TC-145", "FR-056-AC-14")]
    #[test]
    fn refuses_a_number_that_is_not_its_doubles_shortest_text() {
        let long = "0.123456789012345678901234567890123456789012345678901234567890123456789012345";
        for number in [
            "9007199254740993.5",
            "0.1000000000000000000001",
            "1e-400",
            "-1e-400",
            "4.9e-324",
            "9007199254740992.5",
            long,
        ] {
            assert_noncanonical(
                &document_with_count(number),
                Inexact::Number,
                "/package/count",
                number,
            );
        }
        for number in ["9007199254740993", "1e20"] {
            assert_noncanonical(
                &document_with_count(number),
                Inexact::Integer,
                "/package/count",
                number,
            );
        }
        // 2^53 is the double nearest to 9007199254740993.
        assert!(!Decimal::of("9007199254740993").same_value(&Decimal::of("9007199254740992")));
        assert_noncanonical(
            r#"{"a":[0.5,1e-400],"b":9007199254740993}"#,
            Inexact::Number,
            "/a/1",
            "1e-400",
        );
    }

    /// A double with two equally close shortest round-trip texts is spelled
    /// by RFC 8785 with the even last digit, as quire-canonical writes it
    /// (`1125899906842624.25` is `1125899906842624.2`, not `.3`). Only that
    /// spelling is exact: the other refuses `inexact-number`, and the exact
    /// one admits with a tree holding its double and the digest of its text.
    #[trace("TC-145", "FR-056-AC-14")]
    #[test]
    fn a_tie_between_two_shortest_texts_admits_only_the_even_digit() {
        for number in [
            "1500000000000000.2",
            "1125899906842624.2",
            "-1125899906842624.2",
            "2.9802322387695312e-8",
        ] {
            let document = PackageDocument::parse(
                document_with_count(number).as_bytes(),
                fsl_foundation::IntakeLimits::default(),
            )
            .unwrap_or_else(|refusal| panic!("{number}: {refusal:?}"));
            let expected: f64 = number.parse().unwrap();
            assert_eq!(
                document.tree()["package"]["count"].as_f64(),
                Some(expected),
                "{number}"
            );
        }
        for number in [
            "1500000000000000.3",
            "1125899906842624.3",
            "2.9802322387695313e-8",
        ] {
            assert_noncanonical(
                &document_with_count(number),
                Inexact::Number,
                "/package/count",
                number,
            );
        }
    }

    /// ±2^53, every whole number within them, and every number that is
    /// exactly its double's shortest round-trip text admit, however they
    /// are spelled, with the digest of that text: `0.1` and `1.0`, `-0`
    /// (zero has no sign), and the least subnormal `5e-324`. A whole number
    /// within ±2^53 is refused under neither cause.
    #[trace("TC-145", "FR-056-AC-13", "FR-056-AC-14")]
    #[test]
    fn admits_2_53_its_negation_and_every_exact_number() {
        for (number, exact) in [
            ("9007199254740992", Some(9_007_199_254_740_992_i64)),
            ("-9007199254740992", Some(-9_007_199_254_740_992)),
            ("9007199254740991", Some(9_007_199_254_740_991)),
            ("-4503599627370497", Some(-4_503_599_627_370_497)),
            ("1e15", None),
            ("9.007199254740992e15", None),
            ("90071992547409920e-1", None),
            ("9007199254740992.000", None),
            ("0.1", None),
            ("1.0", None),
            ("-0", None),
            ("-0.0", None),
            ("5e-324", None),
            ("1E+2", None),
            ("-1E-2", None),
            ("0.10", None),
        ] {
            let text = document_with_count(number);
            let document =
                PackageDocument::parse(text.as_bytes(), fsl_foundation::IntakeLimits::default())
                    .unwrap_or_else(|refusal| panic!("{number}: {refusal:?}"));
            let count = &document.tree()["package"]["count"];
            if let Some(exact) = exact {
                assert_eq!(count.as_i64(), Some(exact), "{number}");
            }
            let expected: Value = serde_json::from_str(&text).unwrap();
            assert_eq!(count, &expected["package"]["count"], "{number}");
        }
    }

    /// The decision reads the number's text in time linear in its length
    /// and allocates nothing, so a nine-digit exponent decides at once, and
    /// a fraction or exponent of any length decides by exact decimal
    /// reasoning rather than a rounded double. Two texts denote the same
    /// value exactly when their digits and scale agree; zero has no sign.
    #[trace("TC-145", "FR-056-AC-13", "FR-056-AC-14")]
    #[test]
    fn decides_on_the_text_without_rounding() {
        let long_fraction = format!("9007199254740992.{}1", "0".repeat(400));
        let long_exponent = format!("9007199254740993e{}", "0".repeat(400));
        let long_negative_exponent = format!("9007199254740993e-{}1", "0".repeat(400));
        let zeros_then_digits = format!("0.{}9007199254740993e416", "0".repeat(400));
        for (lexeme, beyond) in [
            ("1e999999999", true),
            ("-1E+999999999", true),
            ("1e-999999999", false),
            ("1e99999999999999999999999999999", true),
            ("1e-99999999999999999999999999999", false),
            ("0.0e99999999999999999999999999999", false),
            ("9007199254740992e0", false),
            ("9007199254740993e0", true),
            ("900719925474099.3e1", true),
            ("900719925474099.2e1", false),
            ("10000000000000000", true),
            ("9999999999999999", true),
            ("1000000000000000", false),
            (long_fraction.as_str(), false),
            (long_exponent.as_str(), true),
            (long_negative_exponent.as_str(), false),
            (zeros_then_digits.as_str(), true),
        ] {
            assert_eq!(
                Decimal::of(lexeme).is_whole_beyond_2_53(),
                beyond,
                "{lexeme}"
            );
        }
        let tenth_zeros = format!("0.1{}", "0".repeat(400));
        for (left, right, same) in [
            ("0.1", "1e-1", true),
            ("0.10", "1e-1", true),
            (tenth_zeros.as_str(), "1e-1", true),
            ("100", "1e2", true),
            ("-0", "0e0", true),
            ("-0.0e-999", "0e0", true),
            ("1e-400", "0e0", false),
            ("-1.5", "1.5e0", false),
            ("0.1000000000000000000001", "1e-1", false),
            ("9007199254740993.5", "9.007199254740994e15", false),
            ("1e-99999999999999999999999999999", "0e0", false),
        ] {
            assert_eq!(
                Decimal::of(left).same_value(&Decimal::of(right)),
                same,
                "{left} = {right}"
            );
        }
    }

    /// A repeated member name, which `serde_json` resolves last-wins, is
    /// refused by the one parse as malformed at the repeated name, and a
    /// leading byte order mark at byte 0: RFC 8785 requires I-JSON, so
    /// neither document parses.
    #[trace("TC-145", "FR-056-AC-12")]
    #[test]
    fn a_repeated_member_name_or_byte_order_mark_does_not_parse() {
        for (text, repeated) in [
            (r#"{"a":1,"a":2}"#, r#""a":2"#),
            (r#"{"a":{"x":1},"a":{"y":2}}"#, r#""a":{"y""#),
            (r#"{"o":{"a":1,"a":[1]}}"#, r#""a":[1]"#),
            (r#"{"😀":1,"😀":2}"#, r#""😀":2"#),
        ] {
            assert!(
                serde_json::from_slice::<Value>(text.as_bytes()).is_ok(),
                "{text}"
            );
            let offset = text
                .find(repeated)
                .expect("the repeated name is in the text");
            assert_eq!(
                PackageDocument::parse(text.as_bytes(), fsl_foundation::IntakeLimits::default())
                    .unwrap_err(),
                malformed(
                    "$",
                    "$",
                    &format!(
                        "package document is malformed JSON at byte {offset}: \
                         duplicate member name"
                    )
                ),
                "{text}"
            );
        }

        let bom = b"\xEF\xBB\xBF{}";
        assert_eq!(
            PackageDocument::parse(bom, fsl_foundation::IntakeLimits::default()).unwrap_err(),
            malformed(
                "$",
                "$",
                "package document is malformed JSON at byte 0: unexpected character"
            )
        );
    }

    /// The reader's and the encoder's allocation failures refuse
    /// `resource_exhausted`/`allocation-failed` carrying the bytes requested:
    /// not a limit, and not a malformed document.
    #[trace("TC-729", "FR-259-AC-5")]
    #[test]
    fn an_allocation_failure_refuses_allocation_failed() {
        let expected = allocation_failed(4096);
        assert_eq!(expected.code, Code::ResourceExhausted);
        assert_eq!(
            expected.cause,
            ModelRefusalCause::AllocationFailed { requested: 4096 }
        );
        assert_eq!(expected.cause.as_str(), "allocation-failed");
        assert_eq!(
            read_refusal(
                quire_canonical::ReadError::Allocation { requested: 4096 },
                1,
                2
            ),
            expected
        );
    }

    /// `text` as a reader document, on a 512 KiB thread's behalf: the reader
    /// itself is iterative.
    fn read_text(text: &str) -> quire_canonical::Document {
        quire_canonical::read(text.as_bytes(), u64::MAX).expect("the document reads")
    }

    /// Runs `body` on a 512 KiB thread and fails the test if it overflows.
    fn on_a_small_stack(body: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(body)
            .expect("the test thread spawns")
            .join()
            .expect("the body does not overflow the stack");
    }

    /// TC-730 step 4: a reader tree nested 100,000 deep, far past
    /// `serde_json`'s 128 limit, builds both views on a 512 KiB thread, and
    /// the `serde_json` view drops without recursion.
    #[trace("TC-730", "FR-260-AC-5")]
    #[test]
    fn tc_730_a_tree_nested_100000_deep_builds_both_views_on_a_small_stack() {
        let depth = 100_000;
        let objects = format!("{}null{}", r#"{"k":"#.repeat(depth), "}".repeat(depth));
        for text in [nested_arrays(depth, "0"), objects] {
            on_a_small_stack(move || {
                let document = read_text(&text);
                let tree = value_of(document.root()).expect("the deep tree builds");
                quire_canonical::drop_value(tree);
                drop(json_of(document.root()).expect("the deep tree builds"));
            });
        }
    }

    /// TC-730 step 4: a cached semantic tree reconstructs a `serde_json`
    /// admission view nested 100,000 deep on a 512 KiB thread.
    #[trace("TC-730", "FR-260-AC-5")]
    #[test]
    fn tc_730_a_cached_package_document_nested_100000_deep_reconstructs_on_a_small_stack() {
        on_a_small_stack(|| {
            let document = read_text(&nested_arrays(100_000, "0"));
            let ir = json_of(document.root()).expect("the deep tree builds");
            let bundle = Arc::new(agent_ix_semantic_ir::json::Json::Object(vec![(
                "ir".to_owned(),
                ir,
            )]));
            let package = PackageDocument::from_bundle(
                bundle,
                IntakeLimits::default().with_sequence_maximum(u32::MAX),
            )
            .expect("the cached tree reconstructs");
            drop(package);
        });
    }

    /// TC-730 step 4: a leaf conversion that fails after a 100,000-deep
    /// sibling has finished returns the failure, and the finished sibling
    /// drops without recursion.
    #[trace("TC-730", "FR-260-AC-5")]
    #[test]
    fn tc_730_a_failing_leaf_after_a_deep_sibling_returns_the_failure() {
        on_a_small_stack(|| {
            let text = format!("[{},\"stop\"]", nested_arrays(100_000, "0"));
            let document = read_text(&text);
            let failed = build(
                document.root(),
                |leaf| match leaf {
                    Scalar::String("stop") => Err("stop"),
                    Scalar::Null | Scalar::Bool(_) | Scalar::Number(_) | Scalar::String(_) => {
                        Ok(Value::Null)
                    }
                },
                Value::Array,
                |members| Value::Object(members.into_iter().collect()),
                quire_canonical::drop_value,
            );
            assert_eq!(failed, Err(BuildFault::Scalar("stop")));
        });
    }

    /// TC-730 step 4: a shallow document builds the same trees the
    /// recursive builders built: the `serde_json` tree `serde_json` reads
    /// from the text, and a `Json` with members in document order and each
    /// number by its lexeme.
    #[trace("TC-730", "FR-260-AC-5")]
    #[test]
    fn tc_730_a_shallow_document_builds_the_same_trees() {
        use agent_ix_semantic_ir::json::Json;
        let text = r#"{"a":[1,2.50,"x\\n",null,true,[],{}],"b":{"c":[[false]]},"z":0}"#;
        let document = read_text(text);
        let expected = serde_json::from_str::<Value>(text).expect("serde_json reads it");
        assert_eq!(value_of(document.root()).expect("builds"), expected);
        let semantic = json_of(document.root()).expect("builds semantic JSON");
        assert_eq!(value_from_json(&semantic), Ok(expected));
        let number = |lexeme: &str| Json::Number(lexeme.to_owned());
        assert_eq!(
            json_of(document.root()),
            Ok(Json::Object(vec![
                (
                    "a".to_owned(),
                    Json::Array(vec![
                        number("1"),
                        number("2.50"),
                        Json::Str("x\\n".to_owned()),
                        Json::Null,
                        Json::Bool(true),
                        Json::Array(vec![]),
                        Json::Object(vec![]),
                    ])
                ),
                (
                    "b".to_owned(),
                    Json::Object(vec![(
                        "c".to_owned(),
                        Json::Array(vec![Json::Array(vec![Json::Bool(false)])])
                    )])
                ),
                ("z".to_owned(), number("0")),
            ]))
        );
    }

    /// FR-056: a reader diagnostic is retained with its IR node. The node is
    /// the deepest object on the pointer path that has an identity.
    #[test]
    fn a_member_pointer_resolves_to_the_member_not_the_owning_type() {
        let document = parse_document(
            serde_json::json!({
                "types": [{
                    "identity": "ix://acme/orders/T",
                    "fields": [{"identity": "ix://acme/orders/T/f"}],
                    "operations": [{
                        "identity": "ix://acme/orders/T/op",
                        "params": [{"identity": "ix://acme/orders/T/op/p"}],
                    }],
                    "relationships": [{"identity": "ix://acme/orders/relationship/T-r-T"}],
                }],
            })
            .to_string()
            .as_bytes(),
        );
        let resolve = |pointer: &str| {
            declared_node_for_pointer(&document, pointer)
                .and_then(|node| node.get("identity"))
                .and_then(Value::as_str)
                .map(str::to_owned)
        };
        assert_eq!(
            resolve("/types/0/fields/0/typeRef").as_deref(),
            Some("ix://acme/orders/T/f")
        );
        assert_eq!(
            resolve("/types/0/operations/0").as_deref(),
            Some("ix://acme/orders/T/op")
        );
        assert_eq!(
            resolve("/types/0/operations/0/params/0").as_deref(),
            Some("ix://acme/orders/T/op/p")
        );
        assert_eq!(
            resolve("/types/0/relationships/0/targetEnd/type").as_deref(),
            Some("ix://acme/orders/relationship/T-r-T")
        );
        assert_eq!(
            resolve("/types/0/supertypes/0").as_deref(),
            Some("ix://acme/orders/T")
        );
        assert_eq!(resolve("/types/0/relationships"), None);
    }

    // FSpec FR-154 "Map types" (FR-154-AC-48, FR-154-AC-49; map-type-vectors.json
    // `package_map_types` PM-01..PM-34, TC-234 I35, I36). The vectors are
    // spelled in the FCD wire form; FSL's reader reads the same members.

    const MAPS: &str = "acme/maps";

    /// Reads a document's nodes without the semantic-IR validator. The
    /// validator's schema (filament-core-data) does not yet admit a map's
    /// `keys` and `bound` members, so a map type reaches the reader only
    /// through this entry until it does.
    fn read_unvalidated(
        package: &str,
        document: &PackageDocument,
    ) -> Result<Vec<DomainPackageRecord>, Vec<ModelRefusal>> {
        read_nodes_with_semantic(package, &document.tree, None)
    }

    fn map_document(map: Value, extra: Vec<Value>) -> Value {
        let mut types = vec![map];
        types.extend(extra);
        wire_envelope(MAPS, serde_json::json!([]), Value::Array(types))
    }

    fn base_map() -> Value {
        wire_type(
            "ix://acme/maps/M",
            serde_json::json!("map"),
            serde_json::json!({
                "keys": "ix://filament/native/Text",
                "values": "ix://filament/native/Integer",
                "bound": {"lower": 0, "upper": 2},
            }),
        )
    }

    fn read_map(map: Value) -> Result<Vec<DomainPackageRecord>, Vec<ModelRefusal>> {
        let package = parse_document(map_document(map, Vec::new()).to_string().as_bytes());
        read_unvalidated(MAPS, &package)
    }

    fn the_map(records: &[DomainPackageRecord]) -> &MapTypeRecord {
        records
            .iter()
            .find_map(|record| match record {
                DomainPackageRecord::MapType(map) => Some(map),
                _ => None,
            })
            .expect("the map type is read")
    }

    /// PM-01..PM-03: a map type reads its key type, value type and bound.
    #[trace("FSpec-FR-154-AC-48")]
    #[test]
    fn a_map_type_reads_its_keys_values_and_bound() {
        let records = read_map(base_map()).expect("PM-01: the base map type is admitted");
        let map = the_map(&records);
        assert_eq!(map.keys, ValueTypeRef::Native(NativeValueType::Text));
        assert_eq!(map.values, ValueTypeRef::Native(NativeValueType::Integer));
        assert_eq!((map.lower, map.upper), (0, Some(2)));

        let mut unbounded = base_map();
        unbounded["bound"] = serde_json::json!({"lower": 0});
        let records = read_map(unbounded).expect("PM-02: a bound with no upper is admitted");
        assert_eq!(
            (the_map(&records).lower, the_map(&records).upper),
            (0, None)
        );

        let mut integer = base_map();
        integer["keys"] = serde_json::json!("ix://filament/native/Integer");
        let records = read_map(integer).expect("PM-03: an Integer key is admitted");
        assert_eq!(
            the_map(&records).keys,
            ValueTypeRef::Native(NativeValueType::Integer)
        );
    }

    /// PM-19, PM-21..PM-25, PM-27, PM-29, PM-30: a map type that lacks a
    /// member, or declares a malformed one, refuses `malformed-declaration` at it.
    #[trace("FSpec-FR-154-AC-49")]
    #[test]
    fn a_malformed_map_type_refuses_at_the_member() {
        type Case = (&'static str, fn(&mut Value), &'static str);
        let cases: [Case; 9] = [
            (
                "PM-19",
                |m| drop(m.as_object_mut().unwrap().remove("keys")),
                "keys",
            ),
            (
                "PM-21",
                |m| drop(m.as_object_mut().unwrap().remove("bound")),
                "bound",
            ),
            (
                "PM-22",
                |m| m["bound"] = serde_json::json!("[0, 2]"),
                "bound",
            ),
            (
                "PM-23",
                |m| m["bound"]["lower"] = serde_json::json!(-1),
                "bound",
            ),
            (
                "PM-24",
                |m| m["bound"]["upper"] = serde_json::json!(1.5),
                "bound",
            ),
            (
                "PM-25",
                |m| m["bound"]["ordered"] = serde_json::json!(true),
                "bound",
            ),
            (
                "PM-27",
                |m| m["bound"] = serde_json::json!({"upper": 2}),
                "bound",
            ),
            (
                "PM-29",
                |m| m["items"] = serde_json::json!("ix://filament/native/Text"),
                "items",
            ),
            (
                "PM-30",
                |m| drop(m.as_object_mut().unwrap().remove("values")),
                "values",
            ),
        ];
        for (id, edit, member) in cases {
            let mut map = base_map();
            edit(&mut map);
            let refusals = read_map(map).expect_err(id);
            let refusal = &refusals[0];
            assert_eq!(refusal.code, Code::InvalidModelBinding, "{id}: {refusal:?}");
            assert!(
                matches!(&refusal.cause, ModelRefusalCause::IntakeMalformedDeclaration { node, member: at, .. }
                    if node == "ix://acme/maps/M"
                        && *at == MemberPath::type_definition().name(member)),
                "{id}: {refusal:?}"
            );
            assert_eq!(refusal.cause.as_str(), "malformed-declaration", "{id}");
        }
    }

    /// PM-26, PM-28: a bound whose `lower` is above its `upper`, or above `0`
    /// with no `upper`, refuses `unpreserved-model-meaning` at `bound`.
    #[trace("FSpec-FR-154-AC-49")]
    #[test]
    fn a_map_bound_that_cannot_be_preserved_refuses_unpreserved_model_meaning() {
        for (id, bound) in [
            ("PM-26", serde_json::json!({"lower": 3, "upper": 2})),
            ("PM-28", serde_json::json!({"lower": 1})),
        ] {
            let mut map = base_map();
            map["bound"] = bound;
            let refusals = read_map(map).expect_err(id);
            assert_eq!(refusals[0].code, Code::InvalidModelBinding, "{id}");
            assert!(
                matches!(&refusals[0].cause, ModelRefusalCause::UnpreservedModelMeaning { node, member, .. }
                    if node == "ix://acme/maps/M"
                        && *member == MemberPath::type_definition().name("bound")),
                "{id}: {refusals:?}"
            );
            assert_eq!(
                refusals[0].cause.as_str(),
                "unpreserved-model-meaning",
                "{id}"
            );
        }
        let mut edge = base_map();
        edge["bound"] = serde_json::json!({"lower": 2, "upper": 2});
        read_map(edge).expect("lower equal to upper is preserved");
    }

    /// PM-34: a type of a kind other than `map` that declares `bound` (or
    /// `keys`) refuses `malformed-declaration` at it.
    #[trace("FSpec-FR-154-AC-49")]
    #[test]
    fn a_non_map_type_declaring_bound_or_keys_refuses() {
        for member in ["bound", "keys"] {
            let mut sequence = wire_type(
                "ix://acme/maps/Texts",
                serde_json::json!("sequence"),
                serde_json::json!({"items": "ix://filament/native/Text"}),
            );
            sequence[member] = serde_json::json!({"lower": 0});
            let package = parse_document(map_document(sequence, Vec::new()).to_string().as_bytes());
            let refusals = read_unvalidated(MAPS, &package).expect_err("PM-34");
            assert_eq!(refusals[0].code, Code::InvalidModelBinding, "{member}");
            assert!(
                matches!(&refusals[0].cause, ModelRefusalCause::IntakeMalformedDeclaration { node, member: at, .. }
                    if node == "ix://acme/maps/Texts"
                        && *at == MemberPath::type_definition().name(member)),
                "{member}: {refusals:?}"
            );
        }
    }

    /// FR-154 "Map types" orders a map's failures `keys` eligibility, `values`,
    /// then `bound`: a map with two defects reports the earlier one.
    #[trace("FSpec-FR-154-AC-49")]
    #[test]
    fn a_map_with_two_defects_reports_the_earlier_in_fr_154_order() {
        let texts = || {
            wire_type(
                "ix://acme/maps/Texts",
                serde_json::json!("sequence"),
                serde_json::json!({"items": "ix://filament/native/Text"}),
            )
        };
        let read = |edit: fn(&mut Value)| {
            let mut map = base_map();
            map["keys"] = serde_json::json!("ix://acme/maps/Texts");
            edit(&mut map);
            let package = parse_document(map_document(map, vec![texts()]).to_string().as_bytes());
            read_unvalidated(MAPS, &package).expect_err("the map is refused")
        };
        // An ineligible key and a bound that cannot be preserved: the key.
        let refusals = read(|m| m["bound"] = serde_json::json!({"lower": 3, "upper": 2}));
        assert_eq!(refusals.len(), 1, "{refusals:?}");
        assert_eq!(refusals[0].cause, ModelRefusalCause::OperatorIneligible);
        // An ineligible key and a malformed bound: the key.
        let refusals = read(|m| m["bound"] = serde_json::json!("[0, 2]"));
        assert_eq!(refusals[0].cause, ModelRefusalCause::OperatorIneligible);
        // An ineligible key and absent values: the key.
        let refusals = read(|m| drop(m.as_object_mut().unwrap().remove("values")));
        assert_eq!(refusals[0].cause, ModelRefusalCause::OperatorIneligible);
        // Absent values and a malformed bound: the values (the earlier member).
        let mut map = base_map();
        map.as_object_mut().unwrap().remove("values");
        map["bound"] = serde_json::json!("[0, 2]");
        let refusals = read_map(map).expect_err("the map is refused");
        assert!(
            matches!(&refusals[0].cause, ModelRefusalCause::IntakeMalformedDeclaration { member, .. }
            if *member == MemberPath::type_definition().name("values"))
        );
        // An absent keys and an ineligible-looking values: keys presence first.
        let mut map = base_map();
        map.as_object_mut().unwrap().remove("keys");
        map.as_object_mut().unwrap().remove("values");
        let refusals = read_map(map).expect_err("the map is refused");
        assert!(
            matches!(&refusals[0].cause, ModelRefusalCause::IntakeMalformedDeclaration { member, .. }
            if *member == MemberPath::type_definition().name("keys"))
        );
    }

    fn map_over(keys: ValueTypeRef) -> DomainPackageRecord {
        DomainPackageRecord::MapType(MapTypeRecord {
            key: declaration_key(MAPS, "ix://acme/maps/M"),
            keys,
            values: ValueTypeRef::Native(NativeValueType::Integer),
            lower: 0,
            upper: Some(2),
        })
    }

    fn node(identity: &str) -> Value {
        serde_json::json!({"identity": identity})
    }

    /// PM-03..PM-18, PM-31..PM-33: which key types are scalar key types, and
    /// the refusal each other key type draws at `TypeDefinition.keys`.
    #[trace("FSpec-FR-154-AC-48", "FSpec-FR-154-AC-49")]
    #[test]
    fn only_a_scalar_key_type_keys_a_map() {
        let at = |name: &str| declaration_key(MAPS, &format!("ix://acme/maps/{name}"));
        let package_key = |name: &str| ValueTypeRef::Package(at(name));
        let scalar = |name: &str, domain| {
            DomainPackageRecord::ScalarType(ScalarTypeRecord {
                key: at(name),
                domain,
            })
        };
        let enumeration = |name: &str, payload: Option<ValueTypeRef>| {
            vec![
                DomainPackageRecord::Enum(EnumRecord {
                    key: at(name),
                    name: name.to_owned(),
                    members: vec!["Red".to_owned()],
                }),
                DomainPackageRecord::Variant(VariantRecord {
                    key: at(&format!("{name}/Red")),
                    owner: at(name),
                    case: "Red".to_owned(),
                    payload_type: payload,
                    position: 0,
                }),
            ]
        };
        let mut package = vec![
            scalar("Small", ScalarValueDomain::Integer { lower: 0, upper: 9 }),
            scalar(
                "Price",
                ScalarValueDomain::Decimal(
                    DecimalType::new(
                        Integer::from(-999_i64),
                        Integer::from(999_i64),
                        2,
                        2,
                        RoundingMode::Exact,
                    )
                    .unwrap(),
                ),
            ),
            scalar(
                "NativeRatio",
                ScalarValueDomain::Native(NativeValueType::Rational),
            ),
            scalar(
                "Bounded",
                ScalarValueDomain::Rational {
                    domain: Some(
                        RationalDomain::new(
                            IntegerInterval::new(Integer::from(0_i64), Integer::from(9_i64))
                                .unwrap(),
                            IntegerInterval::new(Integer::from(1_i64), Integer::from(4_i64))
                                .unwrap(),
                        )
                        .unwrap(),
                    ),
                    unit: None,
                },
            ),
            scalar(
                "Ratio",
                ScalarValueDomain::Rational {
                    domain: None,
                    unit: None,
                },
            ),
            DomainPackageRecord::AliasType(AliasTypeRecord {
                key: at("Stopwatch"),
                target: ValueTypeRef::Clock,
            }),
            DomainPackageRecord::AliasType(AliasTypeRecord {
                key: at("Level"),
                target: package_key("Small"),
            }),
            DomainPackageRecord::TupleValueType(TupleValueTypeRecord { key: at("Pair") }),
            DomainPackageRecord::RecordValueType(RecordValueTypeRecord {
                key: at("Cfg"),
                identity_fields: Vec::new(),
                supertypes: Vec::new(),
            }),
            DomainPackageRecord::SequenceType(SequenceTypeRecord {
                key: at("Texts"),
                items: ValueTypeRef::Native(NativeValueType::Text),
            }),
            DomainPackageRecord::OptionType(OptionTypeRecord {
                key: at("OptText"),
                inner: ValueTypeRef::Native(NativeValueType::Text),
            }),
            DomainPackageRecord::MapType(MapTypeRecord {
                key: at("Inner"),
                keys: ValueTypeRef::Native(NativeValueType::Text),
                values: ValueTypeRef::Native(NativeValueType::Integer),
                lower: 0,
                upper: None,
            }),
            DomainPackageRecord::Namespace(NamespaceRecord {
                key: at("Area"),
                members: Vec::new(),
                vocabulary: Vec::new(),
            }),
        ];
        package.extend(enumeration("Color", None));
        package.extend(enumeration(
            "Shape",
            Some(ValueTypeRef::Native(NativeValueType::Integer)),
        ));
        let identities: Vec<Value> = package
            .iter()
            .map(|record| node(&record.key().node))
            .chain([node("ix://acme/maps/M")])
            .collect();
        let check = |keys: ValueTypeRef| {
            let mut records = package.clone();
            records.push(map_over(keys));
            let mut types = identities.clone();
            types.reverse();
            let mut refusals = Vec::new();
            check_map_types(&types, &records, &mut refusals);
            refusals
        };
        // Admitted: PM-03 Integer, PM-04 Int[0, 9], PM-05 enumeration, PM-06
        // unit, PM-07 an alias chain that reaches a scalar.
        for (id, keys) in [
            ("PM-03", ValueTypeRef::Native(NativeValueType::Integer)),
            ("Text", ValueTypeRef::Native(NativeValueType::Text)),
            ("PM-04", package_key("Small")),
            ("PM-05", package_key("Color")),
            ("PM-06", ValueTypeRef::Unit("ms".to_owned())),
            ("PM-07", package_key("Level")),
        ] {
            assert_eq!(check(keys), Vec::new(), "{id}");
        }
        // A bounded Rational scalar type is admitted (FR-154 "Map types").
        assert_eq!(
            check(package_key("Bounded")),
            Vec::new(),
            "bounded Rational"
        );
        // PM-20 (a `keys` naming no node) is the semantic-IR validator's, which
        // does not yet admit `keys`; no reader-level test can reach it.
        // Refused ill_typed/operator-ineligible at TypeDefinition.keys: PM-08
        // Clock, PM-09 its alias, PM-10/11 records, PM-12 Option, PM-13
        // sequence, PM-14 map, PM-15 tuple, PM-16 payload variant, PM-32
        // Decimal, PM-33 Rational.
        for (id, keys) in [
            ("PM-08", ValueTypeRef::Clock),
            ("PM-09", package_key("Stopwatch")),
            ("PM-10/11", package_key("Cfg")),
            ("PM-12", package_key("OptText")),
            ("PM-13", package_key("Texts")),
            ("PM-14", package_key("Inner")),
            ("PM-15", package_key("Pair")),
            ("PM-16", package_key("Shape")),
            ("PM-32", package_key("Price")),
            ("PM-33", ValueTypeRef::Native(NativeValueType::Rational)),
            ("PM-32", ValueTypeRef::Native(NativeValueType::Decimal)),
            ("PM-33", package_key("NativeRatio")),
            ("PM-33", package_key("Ratio")),
        ] {
            let refusals = check(keys);
            assert_eq!(refusals.len(), 1, "{id}: {refusals:?}");
            assert_eq!(refusals[0].code, Code::IllTyped, "{id}");
            assert_eq!(
                refusals[0].cause,
                ModelRefusalCause::OperatorIneligible,
                "{id}"
            );
            assert_eq!(refusals[0].cause.as_str(), "operator-ineligible", "{id}");
            assert!(
                refusals[0].detail.contains("ix://acme/maps/M")
                    && refusals[0].detail.contains("TypeDefinition.keys"),
                "{id}: {}",
                refusals[0].detail
            );
        }
        // PM-31: a node that is no type is malformed at `keys`.
        let refusals = check(package_key("Area"));
        assert_eq!(refusals[0].code, Code::InvalidModelBinding, "PM-31");
        assert!(
            matches!(&refusals[0].cause, ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                if node == "ix://acme/maps/M"
                    && *member == MemberPath::type_definition().name("keys")),
            "PM-31: {refusals:?}"
        );
    }
}

#[cfg(test)]
mod stack_safe_tests {
    use super::*;
    use crate::small_stack::on_small_stack;
    use ix_trace_rs::trace;
    use serde_json::json;

    /// The old recursive body of [`document_declares`].
    fn document_declares_recursive(value: &Value, identity: &str) -> bool {
        match value {
            Value::Object(object) => object.iter().any(|(key, child)| {
                (key == "identity" && child.as_str() == Some(identity))
                    || document_declares_recursive(child, identity)
            }),
            Value::Array(items) => items
                .iter()
                .any(|item| document_declares_recursive(item, identity)),
            _ => false,
        }
    }

    /// Every value of nesting up to `depth` over the identities `ix://a`,
    /// `ix://b`, other strings, objects of up to two members named
    /// `identity` or `other`, and arrays of up to two items.
    fn documents(depth: usize) -> Vec<Value> {
        let mut found = vec![json!("ix://a"), json!("ix://b"), json!(1), Value::Null];
        if depth == 0 {
            return found;
        }
        let inner = documents(depth - 1);
        for first in &inner {
            found.push(json!([first]));
            found.push(json!({"identity": first}));
            found.push(json!({"other": first}));
            for second in inner.iter().take(6) {
                found.push(json!([first, second]));
                found.push(json!({"identity": first, "other": second}));
                found.push(json!({"other": first, "identity": second}));
            }
        }
        found
    }

    /// FR-356-AC-11: the walk of `document_declares` agrees with the
    /// recursive body on every document of nesting two, for each identity
    /// (the first declaration ends the walk; an `identity` member that is
    /// not the identity is still read below).
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_document_declares_matches_recursive() {
        let (mut declared, mut absent) = (0_usize, 0_usize);
        for document in documents(2) {
            for identity in ["ix://a", "ix://b", "ix://c"] {
                let walked = document_declares(&document, identity);
                assert_eq!(walked, document_declares_recursive(&document, identity));
                if walked {
                    declared += 1;
                } else {
                    absent += 1;
                }
            }
        }
        assert!(declared > 100 && absent > 100, "{declared} {absent}");
    }

    /// Take a deep document apart from a heap stack: `serde_json::Value`'s
    /// own drop is recursive.
    fn dismantle(value: Value) {
        let mut pending = vec![value];
        while let Some(value) = pending.pop() {
            match value {
                Value::Array(items) => pending.extend(items),
                Value::Object(object) => pending.extend(object.into_iter().map(|(_, v)| v)),
                _ => {}
            }
        }
    }

    /// FR-356-AC-11: a document nested 100,000 levels (arrays and objects
    /// alternating) is searched on a 512 KiB stack, for an identity at the
    /// bottom and for one it does not declare.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_document_declares_deep() {
        const DEPTH: usize = 100_000;
        on_small_stack(|| {
            let mut document = json!({"identity": "ix://bottom"});
            for level in 0..DEPTH {
                document = if level % 2 == 0 {
                    Value::Array(vec![document])
                } else {
                    let mut object = serde_json::Map::new();
                    object.insert("other".to_owned(), document);
                    Value::Object(object)
                };
            }
            assert!(document_declares(&document, "ix://bottom"));
            assert!(!document_declares(&document, "ix://missing"));
            dismantle(document);
        });
    }
}
