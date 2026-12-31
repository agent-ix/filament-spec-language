// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-106: admit `filament.state.snapshot/v1` and `filament.state.invocation/v1`
//! documents into one typed [`AdmittedObservations`] value for S6a (FR-107),
//! running the eleven ordered admission checks FR-106's Behavior section
//! states, in order, stopping at the first failing condition.
//!
//! # Design note: re-deriving the domain package's effective view
//!
//! `SourceCheckedGraph` resolves a state clause's context and operation
//! frame only as opaque [`EffectiveId`]s (ADR-013 O-05): the raw producer
//! identity strings, population declarations and operation effect frames
//! that admission needs to validate a document against are not retained on
//! the checked package once S3 finishes (they are `check`-internal,
//! consumed by `Lowering` and discarded). This module (which the model ->
//! check import edge must stay empty, FR-074-AC-3, so it never names that
//! type directly) re-admits and re-normalizes each of the caller's own
//! `SourceCheckedGraph::model_selections()`'s domain packages, passed in
//! as [`ClauseFacts`] and `&[DomainPackageRef]`, through the same
//! [`crate::model::intake`]/[`crate::model::normalize`]
//! pipeline `crate::model::intake::admit_unit` already runs at compile time
//! (the caller supplies the same package input FR-056 already requires),
//! and reads population/type/field identities from the resulting
//! [`EffectiveView`]s. This is not a second, divergent source of truth: it
//! is the same admission and normalization `compile` already performed,
//! re-run against the same bytes, so it always succeeds for a package that
//! already compiled -- a re-admission failure is therefore an
//! [`InternalFault`], never a document defect.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use failure::observation_admission as fault;
use filament_exact::{
    Bounds, CollectionKind, EffectiveId, Identifier, NodeKey, ObjectId, ObjectReference, Stop,
    StorageBudget, UniverseId, Value,
};
pub use filament_semantic_value::admission::{AdmissionRecord, PathStep};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded, InternalFault};
use filament_semantic_value::temporal::StateClauseKind;
use filament_semantic_value::value_path::{InvocationDocumentRef, ObservationIdentity};
use fsl_foundation::diagnostic::{Code, LimitExceeded, ALLOCATION_FAILED};
use fsl_foundation::Setting;
use ix_trace_rs::implements;

use crate::model::accounting::ModelNormalizationLimits;
use crate::model::domain_package::DomainPackage;
use crate::model::intake::{admit_selections, read_domain_package, ModelPackageInput};
use crate::model::intake::{
    normalize_model_with_provenance, NormalizedModel, NormalizedModelProvenance, UnitIntakeCause,
};
use crate::model::key::PopulationKey;
use crate::model::normalize::{normalize, EffectiveView, NormalizeOutcome};
use crate::model::object_environment::{ObjectEnvironment, ReferenceOrigins};
mod collection;
pub use collection::{collection_kind_of_tag, collection_tag};
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::domain_package::OperationEffect;
use filament_checked::model::operation::{OperationDeclaration, OperationLookup, OperationTable};
use filament_semantic_value::declaration::TypeEnvironment;

// ---------------------------------------------------------------------------
// Clause facts (the model -> check edge must stay empty, FR-074-AC-3): the
// plain model-level facts a caller reads off its own `check::
// CheckedStateClause`/`SourceCheckedGraph` and passes in here, so this
// module depends on no `check` type. `fsl-replay/src/spine/clause.rs`
// builds these from the checked package it already holds.
// ---------------------------------------------------------------------------

/// The one operation a precondition's or postcondition's clause names
/// (`check::ClauseOperation`'s own two model-level fields, copied out by
/// the caller).
pub struct OperationFacts {
    /// The object type that declares the operation.
    pub declaring: EffectiveId,
    /// The operation itself.
    pub declaration: OperationDeclaration,
}

/// The facts [`admit_observations`] needs about the selected state clause
/// (FR-104's own `check::CheckedStateClause`, read by the caller before
/// this call: `fsl-replay-clause/src/spine/clause.rs` builds this from
/// `SourceCheckedGraph::state_clause`).
pub struct ClauseFacts {
    /// The clause's own minted node identity (FR-107's own lookup key).
    pub identity: filament_exact::NodeKey,
    /// Invariant, precondition or postcondition.
    pub kind: StateClauseKind,
    /// The context object type, by its effective identity.
    pub context: EffectiveId,
    /// The operation a precondition or postcondition names; `None` for an
    /// invariant.
    pub operation: Option<OperationFacts>,
    /// The package's declared operations. An invariant of a state machine
    /// selected by [`ClauseSelectionInput::Context`] names no operation, and
    /// the invocation's own is resolved in the machine it names (FR-106
    /// check 5).
    pub operations: OperationTable,
    /// The domain-package populations the clause names (FR-391), by
    /// declaration identity, each with the observation it reads them at:
    /// FR-106 requires each complete in that observation's snapshot.
    /// `check::CheckedStateClause::named_reads` gives them.
    pub named_populations: Vec<(String, filament_checked::model::observation::Observation)>,
    /// The members the clause's body reads, when that is known: a member the
    /// snapshot's object lacks and the clause never reads does not refuse the
    /// run. `None` when the body calls something whose reads are not seen, so
    /// every declared member is required.
    pub read_members: Option<BTreeSet<String>>,
}

// ---------------------------------------------------------------------------
// Limits
// ---------------------------------------------------------------------------

/// FR-106 Inputs: the document-shape ceilings the read enforces, each named
/// by its setting (FR-255). No ceiling bounds nesting depth: a document of
/// any depth is read under its byte, object and value limits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ObservationLimits {
    /// The document byte ceiling, `observation.input_bytes` (default 2 MiB).
    pub document_bytes: u64,
    /// The objects-per-document ceiling, `observation.objects` (default
    /// 10,000).
    pub objects_per_document: u64,
    /// The values-per-document ceiling, `observation.values` (default
    /// 100,000): every value form of the document counts, nested ones
    /// included.
    pub values_per_document: u64,
    /// How an out-of-range post-state integer is admitted (default
    /// [`PostStateRange::Refuse`]).
    pub post_state: PostStateRange,
}

/// A stripped collection member authenticated by a selected timed size read.
/// Its original extent is captured during admission of the owning snapshot.
pub struct ClockSnapshotShape<'a> {
    /// Effective owner of the complete checked place.
    pub owner: &'a filament_exact::EffectiveId,
    /// The checked path from that owner to the clock collection's slots.
    pub path: &'a [filament_checked::model::timed::ClockPlaceStep],
    /// Whether each held element has a stored clock occupancy bit.
    pub presence: bool,
    /// Private state cell for the admitted shape.
    pub cell: &'a filament_checked::key::DeclarationKey,
}

/// FR-106 check 6.5's post-state rule: inputs are refused, outputs are
/// evidence. A pre-state value and an operation argument outside the
/// declared `Int[lower, upper]` are always refused `invalid_runtime_input`/
/// `invalid-value`. A postcondition invocation's post snapshot is what the
/// subject produced, so an integer outside its declared range there can be
/// admitted exactly, as an [`OutOfRange`] observation.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum PostStateRange {
    /// Refuse the post snapshot's out-of-range integer, as for any input.
    #[default]
    Refuse,
    /// Admit it exactly, never coerced or clamped, and report it in
    /// [`Observation::out_of_range`].
    Witness,
}

/// One integer a post snapshot holds outside its declared `Int[lower,
/// upper]` range: the witness of a violation of the operation's contract
/// (FR-106 check 6.5). The value is the exact one the document holds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OutOfRange {
    /// The object holding the field.
    pub object: ObjectReference,
    /// The field: its declaring object type and declared name.
    pub field: filament_semantic_value::declaration::FieldRef,
    /// The position of the offending element when the field is a
    /// sequence, `None` for a scalar field.
    pub index: Option<usize>,
    /// The field's declared range, shared by clones.
    pub range: filament_exact::StorageBox<filament_exact::IntegerInterval>,
    /// The value observed, shared by clones.
    pub observed: filament_exact::StorageBox<filament_exact::Integer>,
    /// For an integer inside a record value, the record field names from the
    /// field (or sequence element) down to it, outermost first; empty
    /// otherwise.
    pub steps: Vec<PathStep>,
}

impl Default for ObservationLimits {
    #[implements("NFR-141-AC-34")]
    fn default() -> Self {
        Self {
            document_bytes: fsl_foundation::setting::DEFAULT_OBSERVATION_INPUT_BYTES,
            objects_per_document: 10_000,
            values_per_document: 100_000,
            post_state: PostStateRange::Refuse,
        }
    }
}

impl ObservationLimits {
    /// These limits with `observation.input_bytes` set to `bound`.
    #[must_use]
    pub const fn with_document_bytes(mut self, bound: u64) -> Self {
        self.document_bytes = bound;
        self
    }

    /// These limits with `observation.objects` set to `bound`.
    #[must_use]
    pub const fn with_objects_per_document(mut self, bound: u64) -> Self {
        self.objects_per_document = bound;
        self
    }

    /// These limits with `observation.values` set to `bound`.
    #[must_use]
    pub const fn with_values_per_document(mut self, bound: u64) -> Self {
        self.values_per_document = bound;
        self
    }
}

/// FR-255: the one mapping from each field to its setting.
impl fsl_foundation::SettingLimits for ObservationLimits {
    fn bounds(&self) -> Vec<(fsl_foundation::Setting, u64)> {
        use fsl_foundation::Setting;
        vec![
            (Setting::ObservationInputBytes, self.document_bytes),
            (Setting::ObservationObjects, self.objects_per_document),
            (Setting::ObservationValues, self.values_per_document),
        ]
    }

    fn set_bound(&mut self, setting: fsl_foundation::Setting, bound: u64) -> bool {
        use fsl_foundation::Setting;
        match setting {
            Setting::ObservationInputBytes => self.document_bytes = bound,
            Setting::ObservationObjects => self.objects_per_document = bound,
            Setting::ObservationValues => self.values_per_document = bound,
            _ => return false,
        }
        true
    }
}

// ---------------------------------------------------------------------------
// Document identity and selection
// ---------------------------------------------------------------------------

/// FR-001's two source labels, naming one admitted document (FR-106's
/// `DocumentRef`). A document is addressed by these labels alone.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct DocumentRef {
    /// The `authority` label.
    pub authority: String,
    /// The `identity` label.
    pub identity: String,
}

/// The anchor an invariant's current snapshot names: `{kind, name}`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedAnchor {
    /// `initialization` or `handler`.
    pub kind: AnchorKind,
    /// The named initialization or handler.
    pub name: String,
}

/// The anchor kind (FR-106 "Document forms").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AnchorKind {
    /// `initialization`.
    Initialization,
    /// `handler`.
    Handler,
}

impl AnchorKind {
    fn as_str(self) -> &'static str {
        match self {
            Self::Initialization => "initialization",
            Self::Handler => "handler",
        }
    }
}

/// An object reference by population and key (FR-106's `ObjectRef`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedObject {
    /// The population identity.
    pub population: PopulationKey,
    /// The object's declared key.
    pub key: String,
}

/// FR-106's `ClauseSelection`: names the clause by its `QualifiedName` and
/// one observation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseSelection {
    /// The selected clause's declared name.
    pub name: String,
    /// The selected observation input.
    pub input: ClauseSelectionInput,
}

/// [`ClauseSelection`]'s observation half.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClauseSelectionInput {
    /// An invariant's current snapshot, anchor and self object.
    Current {
        /// The current snapshot document.
        snapshot: DocumentRef,
        /// The selected anchor.
        anchor: SelectedAnchor,
        /// The selected self object: none for a clause whose receiver is a
        /// state machine's context, which has no object identity.
        self_object: Option<SelectedObject>,
    },
    /// A precondition's pre-call observation: the operation's pre state,
    /// the self object and the parameter values, before the operation
    /// runs. It has no post snapshot, result or delta.
    PreCall {
        /// The pre snapshot document.
        snapshot: DocumentRef,
        /// The selected self object: none for a clause whose receiver is a
        /// state machine's context.
        self_object: Option<SelectedObject>,
        /// Each declared parameter's value, by parameter name.
        parameters: BTreeMap<Identifier, SnapshotValue>,
    },
    /// A precondition's or postcondition's invocation document.
    Invocation {
        /// The invocation document.
        invocation: DocumentRef,
    },
    /// The invariant of a state machine over one side of an invocation of
    /// one of its operations: the machine's context in the invocation's `pre`
    /// or its `post` snapshot (FSpec FR-208-AC-10).
    Context {
        /// The invocation document.
        invocation: DocumentRef,
        /// Which of the invocation's snapshots the invariant is read in.
        side: ContextSide,
    },
}

/// The snapshot of an invocation a [`ClauseSelectionInput::Context`] reads.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ContextSide {
    /// The invocation's `pre` snapshot.
    Pre,
    /// The invocation's `post` snapshot.
    Post,
}

impl ClauseSelection {
    /// The selection with every declaration name it spells rewritten to the
    /// declaration it names (FR-106 "Document forms").
    fn resolved(&self, views: &[ModelView]) -> Self {
        let names = DeclarationNames::new(views);
        let rename = |name: &str| names.resolve(name);
        let object = |object: &Option<SelectedObject>| {
            object.as_ref().map(|object| SelectedObject {
                population: PopulationKey::decode(rename(object.population.as_str())),
                key: object.key.clone(),
            })
        };
        let input = match &self.input {
            ClauseSelectionInput::Current {
                snapshot,
                anchor,
                self_object,
            } => ClauseSelectionInput::Current {
                snapshot: snapshot.clone(),
                anchor: anchor.clone(),
                self_object: object(self_object),
            },
            ClauseSelectionInput::PreCall {
                snapshot,
                self_object,
                parameters,
            } => ClauseSelectionInput::PreCall {
                snapshot: snapshot.clone(),
                self_object: object(self_object),
                parameters: parameters
                    .iter()
                    .map(|(name, value)| {
                        let mut value = value.clone();
                        value.rename_populations(&rename);
                        (name.clone(), value)
                    })
                    .collect(),
            },
            other => other.clone(),
        };
        Self {
            name: self.name.clone(),
            input,
        }
    }
}

impl ClauseSelectionInput {
    /// Which of the four observation forms this input is.
    pub fn form(&self) -> ObservationForm {
        match self {
            Self::Current { .. } => ObservationForm::Current,
            Self::PreCall { .. } => ObservationForm::PreCall,
            Self::Invocation { .. } => ObservationForm::Invocation,
            Self::Context { .. } => ObservationForm::Context,
        }
    }
}

/// The form of a [`ClauseSelectionInput`], without its documents.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ObservationForm {
    /// A current snapshot, its anchor and the self object.
    Current,
    /// A pre snapshot, the self object and the parameters.
    PreCall,
    /// An invocation document.
    Invocation,
    /// One side of an invocation document, for a state machine's invariant.
    Context,
}

impl std::fmt::Display for ObservationForm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Current => "current",
            Self::PreCall => "pre-call",
            Self::Invocation => "invocation",
            Self::Context => "context",
        })
    }
}

// ---------------------------------------------------------------------------
// Admission failure
// ---------------------------------------------------------------------------

/// Build the shared FR-130 record at the FR-106 classification site.
pub(crate) fn admission_record(code: Code, cause: &'static str) -> AdmissionRecord {
    AdmissionRecord {
        catalog: CatalogCode::new(code.as_str(), cause),
        fields: BTreeMap::new().into(),
        path: Vec::new(),
        kernel: None,
    }
}

pub(crate) trait AdmissionRecordExt {
    fn with(self, key: &'static str, value: impl Into<String>) -> Self;
    fn at(self, path: Vec<PathStep>) -> Self;
    fn kernel_class(self, class: filament_exact::ConstructionCause) -> Self;
}

impl AdmissionRecordExt for AdmissionRecord {
    fn with(mut self, key: &'static str, value: impl Into<String>) -> Self {
        self.fields.insert(key, value.into());
        self
    }

    fn at(mut self, path: Vec<PathStep>) -> Self {
        self.path = path;
        self
    }

    fn kernel_class(mut self, class: filament_exact::ConstructionCause) -> Self {
        self.kernel = Some(class);
        self
    }
}

/// FR-106 Outputs: admission's non-`Ok` result.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum AdmissionFailure {
    /// A real input defect: no `AdmittedObservations` and no truth value.
    #[error("admission refused: {}/{}", .0.catalog.code(), .0.catalog.cause())]
    Refused(Box<AdmissionRecord>),
    /// Missing evidence, or an unresolved object/subtype closure: no
    /// `AdmittedObservations`, distinct from a refusal (FR-106 checks 1.1,
    /// 7).
    #[error("admission incomplete: {}/{}", .0.catalog.code(), .0.catalog.cause())]
    Incomplete(Box<AdmissionRecord>),
    /// A broken invariant of admission itself (never a document defect):
    /// the re-supplied domain packages do not re-normalize the way the
    /// already-compiled package did.
    #[error("internal fault in admission: {}: {}", .0.stage(), .0.invariant())]
    Fault(InternalFault),
    /// The caller's bounds or storage stopped admission, or the caller
    /// cancelled it: no verdict about the document.
    #[error("admission stopped: {0:?}")]
    Stopped(Stop),
    /// A stop FSL holds only as its FR-286 record: a named search bound of
    /// this admission, or a stop a model key or expansion already recorded.
    /// There is no kernel stop.
    #[error("admission stopped with a record: {0:?}")]
    Recorded(fsl_foundation::stop_record::StopRecord),
}

impl From<Stop> for AdmissionFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

fn refuse(record: AdmissionRecord) -> AdmissionFailure {
    AdmissionFailure::Refused(Box::new(record))
}

fn incomplete(record: AdmissionRecord) -> AdmissionFailure {
    AdmissionFailure::Incomplete(Box::new(record))
}

/// A refused document value with its record, or a kernel stop of the
/// caller's bounds and storage met while admitting it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RecordFailure {
    /// The value is refused; the record names why.
    Record(AdmissionRecord),
    /// The kernel stopped the admission.
    Stopped(Stop),
}

impl RecordFailure {
    /// This failure as a refusal of the admission, or its stop.
    pub(crate) fn refused(self) -> AdmissionFailure {
        self.into_failure(refuse)
    }

    /// The record classified by `classify`, or the stop unchanged.
    pub(crate) fn into_failure(
        self,
        classify: impl FnOnce(AdmissionRecord) -> AdmissionFailure,
    ) -> AdmissionFailure {
        match self {
            Self::Record(record) => classify(record),
            Self::Stopped(stop) => AdmissionFailure::Stopped(stop),
        }
    }
}

impl From<AdmissionRecord> for RecordFailure {
    fn from(record: AdmissionRecord) -> Self {
        Self::Record(record)
    }
}

impl From<Stop> for RecordFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl AdmissionRecordExt for RecordFailure {
    fn with(self, key: &'static str, value: impl Into<String>) -> Self {
        match self {
            Self::Record(record) => Self::Record(record.with(key, value)),
            stopped @ Self::Stopped(_) => stopped,
        }
    }

    fn at(self, path: Vec<PathStep>) -> Self {
        match self {
            Self::Record(record) => Self::Record(record.at(path)),
            stopped @ Self::Stopped(_) => stopped,
        }
    }

    fn kernel_class(self, class: filament_exact::ConstructionCause) -> Self {
        match self {
            Self::Record(record) => Self::Record(record.kernel_class(class)),
            stopped @ Self::Stopped(_) => stopped,
        }
    }
}

/// The completed value of a kernel operation, or its stop.
pub(crate) fn completed<T>(outcome: filament_exact::Outcome<T>) -> Result<T, Stop> {
    match outcome {
        filament_exact::Outcome::Completed(value) => Ok(value),
        filament_exact::Outcome::Stopped(stop) => Err(stop),
    }
}

// ---------------------------------------------------------------------------
// Admitted output
// ---------------------------------------------------------------------------

/// One admitted observation instant (current, pre or post): its document
/// identity and an [`ObjectEnvironment`] holding every field value of every
/// admitted object of that instant, plus which populations were admitted
/// `complete`.
#[derive(Clone, Debug)]
pub struct Observation {
    /// The document's identity.
    pub identity: DocumentRef,
    /// Every field value of every object this instant admitted.
    pub environment: ObjectEnvironment,
    /// The populations this instant admitted, each with whether it was
    /// declared `complete`.
    pub populations: BTreeMap<PopulationKey, bool>,
    /// Every integer this instant holds outside its declared range, in
    /// walk order: empty unless this is a post instant admitted under
    /// [`PostStateRange::Witness`].
    pub out_of_range: Vec<OutOfRange>,
}

pub(super) fn typed_population_map<T>(values: BTreeMap<String, T>) -> BTreeMap<PopulationKey, T> {
    values
        .into_iter()
        .map(|(key, value)| (PopulationKey::decode(key), value))
        .collect()
}

/// FR-652's no-clause value-invariant input: a current snapshot and, when
/// requested, the values admitted from one invocation. This deliberately
/// carries no clause identity or synthetic receiver.
#[derive(Debug)]
pub struct ValueInvariantObservations {
    /// The explicitly selected current snapshot.
    pub current: Observation,
    /// The invocation's pre snapshot, when an invocation was selected.
    pub pre: Option<Observation>,
    /// The invocation's post snapshot, when an invocation was selected.
    pub post: Option<Observation>,
    /// The admitted invocation identity.
    pub invocation: Option<DocumentRef>,
    /// Whether the receiver is an object or state-machine context.
    pub self_kind: SelfKind,
    /// The state machine context at pre, when applicable.
    pub receiver_pre: Option<ObjectReference>,
    /// The state machine context at post, when applicable.
    pub receiver_post: Option<ObjectReference>,
    /// The invocation's admitted parameters.
    pub parameters: Vec<(String, Value)>,
    /// The invocation's admitted result.
    pub result: Option<Value>,
}

/// Recheck explicit protocol-reference population provenance against an
/// admitted current snapshot, including FR-106's retained recursive closure.
/// Each tuple is `(reference, exact population node, value-relative path)`.
/// The population is never inferred from a reference's present membership.
/// Clock-reference data requires the actual declaration table and runtime
/// identity byte limit. Its explicit owner population retains the same
/// completeness and recursive closure obligations as ordinary reference seeds.
pub fn admit_protocol_reference_seeds(
    types: &TypeEnvironment,
    observation: &Observation,
    seeds: &[(ObjectReference, filament_exact::NodeKey, Vec<PathStep>)],
    clock_context: Option<(
        &super::clock_reference::normalization::ClockDeclarationTable,
        filament_semantic_value::identity_limits::IdentityLimits,
    )>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), AdmissionFailure> {
    let environment = &observation.environment;
    let mut required: Vec<(PopulationKey, Vec<PathStep>)> = Vec::new();
    for (reference, node, path) in seeds {
        let Some(provenance) = environment.population_provenance(node) else {
            let population = fsl_foundation::diagnostic::Spelling::new(bounds, storage)
                .key(node)
                .map_err(AdmissionFailure::Stopped)?;
            let mut record = admission_record(Code::InvalidModelBinding, "wrong-model-selection")
                .with("population", population);
            record.path = path.clone();
            return Err(refuse(record));
        };
        if !super::clock_reference::is_clock_type(reference.object_type()) {
            let mut compatible = false;
            for (member, universe) in provenance.member_types() {
                if reference.universe() == universe
                    && types.conforms(reference.object_type(), member, bounds, storage)?
                {
                    compatible = true;
                    break;
                }
            }
            if !compatible {
                let mut record = admission_record(Code::InvalidRuntimeInput, "wrong-value-kind")
                    .with("population", provenance.declaration().node.clone());
                record.path = path.clone();
                return Err(refuse(record));
            }
        }
        let identity = PopulationKey::from_declaration(provenance.declaration());
        if !required.iter().any(|(held, _)| *held == identity) {
            required.push((identity, path.clone()));
        }
    }

    let mut index = 0;
    while index < required.len() {
        let (population, path) = required[index].clone();
        let Some(closure) = environment.population_reference_closure(&population) else {
            return Err(fault("admitted-population-has-reference-closure"));
        };
        for nested in closure {
            if !required.iter().any(|(held, _)| held == nested) {
                required.push((nested.clone(), path.clone()));
            }
        }
        index += 1;
    }

    // FR-106-AC-65: a seed population with no snapshot row is a missing
    // required artifact; a listed row not marked `complete` is incomplete
    // scope. Both stop admission before check 8.
    for (population, path) in &required {
        let cause = match environment.population_completeness().get(population) {
            Some(true) => continue,
            Some(false) => "incomplete-scope",
            None => "missing-required-artifact",
        };
        let mut record = admission_record(Code::IncompletePopulation, cause)
            .with("population", population.as_str().to_owned());
        record.path = path.clone();
        return Err(incomplete(record));
    }

    for (reference, node, path) in seeds {
        let Some(provenance) = environment.population_provenance(node) else {
            return Err(fault("validated-protocol-population-stays-admitted"));
        };
        if super::clock_reference::is_clock_type(reference.object_type()) {
            admit_protocol_clock_seed(
                types,
                environment,
                reference,
                node,
                provenance,
                clock_context,
                bounds,
                storage,
            )
            .map_err(|failure| failure.at(path.clone()).refused())?;
            continue;
        }
        let population = PopulationKey::from_declaration(provenance.declaration());
        let present = environment
            .population_members(&population)
            .is_some_and(|members| members.contains(reference));
        if !present {
            let mut record = admission_record(
                Code::DanglingReference,
                "absent-target-in-complete-population",
            )
            .with("population", population.as_str().to_owned())
            .with("object", reference.object().to_string());
            record.path = path.clone();
            return Err(refuse(record));
        }
    }
    Ok(())
}

/// Decode a transported `place/v2` identity under the runtime identity limits,
/// mapping a malformed identity to `invalid-value` and a resource refusal to
/// its typed limit record.
pub(super) fn decode_clock_identity(
    text: &str,
    limits: filament_semantic_value::identity_limits::IdentityLimits,
) -> Result<super::clock_reference::identity::PlaceIdentity, RecordFailure> {
    use super::clock_reference::identity::{IdentityError, PlaceIdentity};
    PlaceIdentity::decode(text, filament_canonical::Limits::new(limits.input_bytes)).map_err(
        |error| match error {
            IdentityError::Canonical(filament_canonical::Error::Limit(limit))
            | IdentityError::Read(filament_canonical::ReadError::Limit(limit)) => {
                limit_record(&LimitExceeded::new(
                    Setting::IdentityInputBytes,
                    limit.bound,
                    u128::from(limit.required),
                ))
                .into()
            }
            IdentityError::Canonical(filament_canonical::Error::Allocation { requested })
            | IdentityError::Read(filament_canonical::ReadError::Allocation { requested }) => {
                allocation_failed_record(requested).into()
            }
            IdentityError::Stopped(stop) => RecordFailure::Stopped(stop),
            IdentityError::Malformed | IdentityError::Canonical(_) | IdentityError::Read(_) => {
                admission_record(Code::InvalidRuntimeInput, "invalid-value").into()
            }
        },
    )
}

#[implements("FR-106-AC-65", "FR-390-AC-6")]
fn admit_protocol_clock_seed(
    types: &TypeEnvironment,
    environment: &ObjectEnvironment,
    reference: &ObjectReference,
    node: &filament_exact::NodeKey,
    provenance: &super::object_environment::PopulationProvenance,
    context: Option<(
        &super::clock_reference::normalization::ClockDeclarationTable,
        filament_semantic_value::identity_limits::IdentityLimits,
    )>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), RecordFailure> {
    let Some((table, limits)) = context else {
        return Err(
            admission_record(Code::UnknownRequiredFeature, "unsupported-feature")
                .with("reason", "clock-reference-binder-authority")
                .into(),
        );
    };
    let identity = decode_clock_identity(reference.object().as_str(), limits)?;
    let declarations = table.source_declarations();
    let scope = declarations
        .declaration_scope_for_node(node)
        .or_else(|| declarations.catalog_scope(provenance.declaration()))
        .ok_or_else(|| {
            RecordFailure::from(
                admission_record(Code::UnknownRequiredFeature, "unsupported-feature")
                    .with("reason", "missing-type-representation"),
            )
        })?;
    let dangling = || {
        admission_record(
            Code::DanglingReference,
            "absent-target-in-complete-population",
        )
        .with("population", provenance.declaration().node.clone())
        .with("object", reference.object().to_string())
    };
    let owner = environment
        .population_members(&PopulationKey::from_declaration(provenance.declaration()))
        .and_then(|members| {
            members
                .iter()
                .find(|member| member.object().as_str() == identity.owner)
        })
        .ok_or_else(dangling)?;
    // Authenticate context independently of whether a clock path survives.
    if &identity.population != scope
        || reference.universe() != owner.universe()
        || !super::clock_reference::is_declared_owner_scope(
            &identity.template.scope,
            owner,
            table,
            types,
            bounds,
            storage,
        )?
    {
        return Err(admission_record(Code::InvalidRuntimeInput, "invalid-value").into());
    }
    if !super::clock_reference::is_declared_identity(
        &identity, scope, owner, table, types, bounds, storage,
    )? {
        return Err(dangling().into());
    }
    Ok(())
}

/// The amount [`ObservationLimits`]' three document-shape ceilings actually
/// consumed, across every document one [`admit_observations`] or
/// [`admit_current_snapshot`] call successfully read (FR-109 Outputs'
/// "the admission work", distinct from `filament_exact::LimitKind`, which
/// counts `filament-exact`'s own value-family scalar charges: admission has
/// no analogue of `integer_bits`/`steps`, so reusing that enum would
/// misreport kinds admission never touches, SR-751 FND-002 round 2).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct AdmissionUsage {
    /// The sum of every admitted document's byte length.
    pub document_bytes: u64,
    /// The sum of every admitted document's object count.
    pub objects: u64,
    /// The sum of every admitted document's value-form count, nested forms
    /// included.
    pub values: u64,
}

impl AdmissionUsage {
    fn merged_with(self, other: Self) -> Self {
        Self {
            document_bytes: self.document_bytes + other.document_bytes,
            objects: self.objects + other.objects,
            values: self.values + other.values,
        }
    }
}

/// What `self` is in an admitted observation set (FR-107 "The receiver path").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SelfKind {
    /// An object with a declared object identity (FSpec FR-204).
    Object,
    /// A state machine's context, with no declared object identity.
    Context,
}

impl SelfKind {
    fn of(state_machine: bool) -> Self {
        if state_machine {
            Self::Context
        } else {
            Self::Object
        }
    }
}

/// The actual sparse origins of the invocation's admitted values.
#[derive(Clone, Debug, Default)]
pub struct AdmittedValueOrigins {
    /// Parameter origins under their original admitted declaration names.
    pub parameters: BTreeMap<String, ReferenceOrigins>,
    /// Result origins, selected against the post snapshot.
    pub result: ReferenceOrigins,
}

/// FR-106 Outputs: one typed observation set admitted for S6a.
#[derive(Debug)]
pub struct AdmittedObservations<O = Observation> {
    /// FR-109 Outputs' admission usage, summed over every document this
    /// call actually read (`current` alone, or `pre` and/or `post`).
    pub usage: AdmissionUsage,
    /// The node identity of the state clause these observations were
    /// admitted for (FR-107's `ObservationsMismatch` check).
    pub clause: filament_exact::NodeKey,
    /// The observation an invariant is evaluated in: a current snapshot, or
    /// for a state machine's invariant selected by `Context` the snapshot of
    /// the selected side, holding the machine's one context.
    pub current: Option<O>,
    /// The pre observation: an invocation's pre snapshot, or a pre-call
    /// observation's one snapshot.
    pub pre: Option<O>,
    /// The post observation: present for an invocation selected for a
    /// postcondition; absent for a current observation and for a pre-call
    /// observation, whether selected by `PreCall` or by `Invocation`.
    pub post: Option<O>,
    /// The selected self object's reference.
    pub self_object: ObjectReference,
    /// The actual population explicitly selected for this receiver. Context
    /// receivers and unattributed trusted values have no population origin.
    pub self_population: Option<filament_exact::NodeKey>,
    /// The selected invocation, whatever kind `self` is: some for a
    /// postcondition and for a precondition selected by `Invocation`, none
    /// for an invariant and for a precondition selected by `PreCall`.
    /// Evaluators root receiver, parameter and result value paths at it.
    pub invocation: Option<DocumentRef>,
    /// Whether `self` is an object with a declared object identity or a
    /// state machine's context, which has none (FSpec FR-208).
    pub self_kind: SelfKind,
    /// The pre-observation receiver context's evaluator reference, when
    /// this is a state-machine invocation.
    pub receiver_pre: Option<ObjectReference>,
    /// The post-observation receiver context's evaluator reference, when
    /// this is a state-machine invocation with a post observation.
    pub receiver_post: Option<ObjectReference>,
    /// The parameter values of an invocation or a pre-call observation, in
    /// declared order (empty for an invariant).
    pub parameters: Vec<(String, Value)>,
    /// Explicit parameter/result attribution retained beside their values.
    pub value_origins: AdmittedValueOrigins,
    /// The invocation's result value, or `None` for an operation with no
    /// result (empty for an invariant).
    pub result: Option<Value>,
    /// The invocation's admitted `created` object references.
    pub created: Vec<ObjectReference>,
    /// The invocation's admitted `deleted` object references.
    pub deleted: Vec<ObjectReference>,
}

// ---------------------------------------------------------------------------
// Raw value grammar (FR-106 "Document forms")
// ---------------------------------------------------------------------------

/// One value in FR-106's snapshot value form ("Document forms"): an object
/// field's value in a snapshot, a parameter or result of an invocation, or
/// a parameter of a `PreCall` selection. An integer keeps its FR-038
/// decimal spelling; admission checks it against the declared type.
///
/// A value of any depth is held in one flat arena, so building, cloning,
/// comparing, printing and dropping it never recurse with its nesting
/// (FR-261, ADR-030): [`Self::form`] views the root, and each nested value
/// is reached through a [`RawValue`] handle.
#[derive(Clone, Debug)]
pub struct SnapshotValue {
    nodes: Vec<RawNode>,
    root: usize,
}

/// One value form of a [`SnapshotValue`]'s arena; a nested value is the
/// index of its own node.
#[derive(Clone, Debug, Eq, PartialEq)]
enum RawNode {
    /// A non-object supplied where the native value grammar requires an object.
    NonObject,
    /// An object envelope that cannot be read without its declared kind.
    ObjectMembers(Vec<String>),
    Boolean(bool),
    Integer(String),
    /// A value object with a `kind` member, kept as read so admission judges
    /// it in the native payload order.
    Native(NativeObject),
    Absent,
    Present(usize),
    Reference(SelectedObject),
    /// `{"sequence" | "set" | "bag" | "ordered-set": [<value>, ...]}`: the
    /// kind and the index of each item's node, in document order.
    Collection {
        kind: CollectionKind,
        items: Vec<usize>,
    },
    /// `{"tuple": {"type": ..., "components": [...]}}` as read.
    Tuple {
        type_identity: Option<String>,
        components: Option<Vec<usize>>,
        extra_member: bool,
        invalid_components: bool,
        invalid_type: bool,
    },
    /// `{"record": {"type": .., "fields": {..}}}`: the record's `type`
    /// identity and its fields in document order, each the index of its
    /// value's node.
    Record {
        type_identity: String,
        fields: Vec<(String, usize)>,
        extra_member: bool,
    },
    /// `{"variant": {"type": .., "case": ..}}` as read: each of the two
    /// members when present, and whether the payload holds any other member
    /// (FR-360 item 9 judges those defects in its own order).
    Variant {
        type_identity: Option<String>,
        case: Option<String>,
        extra_member: bool,
        components: Option<Vec<usize>>,
        invalid_components: bool,
        invalid_type: bool,
        invalid_case: bool,
    },
}

/// The form of one value of a [`SnapshotValue`], with nested values as
/// handles.
#[derive(Clone, Copy, Debug)]
pub enum RawForm<'v> {
    /// A non-object retained for typed wrong-value-kind refusal after the
    /// enclosing collection's envelope and cardinality checks.
    NonObject,
    /// The member names of a defective object envelope, in document order.
    /// Admission uses the declared collection kind to distinguish missing,
    /// unknown and wrong-kind members before reading any element.
    ObjectMembers(&'v [String]),
    /// `{"boolean": true|false}`.
    Boolean(bool),
    /// `{"integer": "<decimal>"}`.
    Integer(&'v str),
    /// A value object with a `kind` member: `{"kind": "string", "text": ..}`,
    /// `{"kind": "uuid", "text": ..}` or `{"kind": "timestamp",
    /// "nanoseconds": ..}`, or a defective one, as read.
    Native(RawNative<'v>),
    /// `{"absent": {}}`.
    Absent,
    /// `{"present": <value>}`.
    Present(RawValue<'v>),
    /// `{"reference": {"population": ..., "key": ...}}`.
    Reference(&'v SelectedObject),
    /// `{"sequence": [..]}`, `{"set": [..]}`, `{"bag": [..]}` or
    /// `{"ordered-set": [..]}`: the kind its tag names and its items in
    /// document order.
    Collection(CollectionKind, RawItems<'v>),
    /// `{"tuple": {"type": ..., "components": [...]}}` as read.
    Tuple(RawTuple<'v>),
    /// `{"record": {"type": <declaration identity>, "fields": {..}}}`.
    Record(RawRecord<'v>),
    /// `{"variant": {"type": <declaration identity>, "case": <case name>}}`.
    Variant(RawVariant<'v>),
}

/// A `variant` value as read: the members of its payload, whichever it
/// holds (FR-360 item 9).
#[derive(Clone, Copy, Debug)]
pub struct RawVariant<'v> {
    type_identity: Option<&'v str>,
    case: Option<&'v str>,
    extra_member: bool,
    components: Option<RawItems<'v>>,
    invalid_components: bool,
    invalid_type: bool,
    invalid_case: bool,
}

/// A nominal tuple payload, preserving its envelope and component order.
#[derive(Clone, Copy, Debug)]
pub struct RawTuple<'v> {
    type_identity: Option<&'v str>,
    components: Option<RawItems<'v>>,
    extra_member: bool,
    invalid_components: bool,
    invalid_type: bool,
}

impl<'v> RawTuple<'v> {
    /// The tuple declaration identity, when present as text.
    #[must_use]
    pub fn type_identity(self) -> Option<&'v str> {
        self.type_identity
    }

    /// The component values in source order, when `components` is an array.
    #[must_use]
    pub fn components(self) -> Option<RawItems<'v>> {
        self.components
    }

    /// Whether the payload has an unrecognized member.
    #[must_use]
    pub fn has_extra_member(self) -> bool {
        self.extra_member
    }

    /// Whether `components` is present with a non-array payload.
    #[must_use]
    pub fn has_invalid_components(self) -> bool {
        self.invalid_components
    }

    /// Whether `type` is present with a non-string payload.
    #[must_use]
    pub fn has_invalid_type(self) -> bool {
        self.invalid_type
    }
}

impl<'v> RawVariant<'v> {
    /// The `type` member: the IR node identity of the variant type, if the
    /// payload has one.
    #[must_use]
    pub fn type_identity(self) -> Option<&'v str> {
        self.type_identity
    }

    /// The `case` member: the exact declared case name, if the payload has
    /// one.
    #[must_use]
    pub fn case(self) -> Option<&'v str> {
        self.case
    }

    /// Whether the payload holds a member other than `type` and `case`.
    #[must_use]
    pub fn has_extra_member(self) -> bool {
        self.extra_member
    }

    /// The `components` payload in source order, when it is an array.
    #[must_use]
    pub fn components(self) -> Option<RawItems<'v>> {
        self.components
    }

    /// Whether `components` was present with a non-array payload.
    #[must_use]
    pub fn has_invalid_components(self) -> bool {
        self.invalid_components
    }

    /// Whether `type` or `case` is present with a non-string payload.
    #[must_use]
    pub fn has_invalid_identity(self) -> bool {
        self.invalid_type || self.invalid_case
    }

    /// Whether `type` is present with a non-string payload.
    #[must_use]
    pub fn has_invalid_type(self) -> bool {
        self.invalid_type
    }

    /// Whether `case` is present with a non-string payload.
    #[must_use]
    pub fn has_invalid_case(self) -> bool {
        self.invalid_case
    }
}

/// The kind of an FR-106 native payload value, including FR-056's K2
/// payloads and exact numeric forms.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeKind {
    /// `"string"`.
    String,
    /// `"uuid"`.
    Uuid,
    /// `"timestamp"`.
    Timestamp,
    /// `"bytes"`.
    Bytes,
    /// `"json_object"`.
    JsonObject,
    /// `"text"`: admitted only into a `Text[min, max; profile]` slot; every
    /// other slot refuses it `wrong-value-kind` (FR-106-AC-35).
    Text,
    /// `"quantity"`: admitted only into a `Quantity<u>` slot of its unit
    /// (FR-106 "A Quantity value").
    Quantity,
    /// `"rational"`: a bounded Rational or a Quantity's magnitude.
    Rational,
    /// `"decimal"`: a Decimal or a Quantity's magnitude.
    Decimal,
    /// `float32`: an exact binary32 bit pattern.
    Float32,
    /// `float64`: an exact binary64 bit pattern.
    Float64,
}

/// A native payload object's `kind` member as read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RawNativeKind {
    /// Not a JSON string.
    NotText,
    /// A string that names no native kind.
    Unknown,
    /// A native kind.
    Known(NativeKind),
}

/// A native payload object as read, outside its `kind` member: every other
/// member in document order, its text or `None` where it is not a JSON
/// string.
#[derive(Clone, Debug, Eq, PartialEq)]
struct NativeObject {
    kind: RawNativeKind,
    members: Vec<(String, Option<String>)>,
    /// The position of the `kind` member among all the members, in document
    /// order.
    kind_at: usize,
    /// Each member that is itself a payload object (a Quantity's
    /// `magnitude`), by name; it is also in `members`, with no text.
    objects: Vec<(String, NativeObject)>,
}

/// A native payload object as read (see [`RawForm::Native`]).
#[derive(Clone, Copy, Debug)]
pub struct RawNative<'v> {
    kind: RawNativeKind,
    members: &'v [(String, Option<String>)],
    kind_at: usize,
    objects: &'v [(String, NativeObject)],
}

impl<'v> RawNative<'v> {
    /// The `kind` member.
    #[must_use]
    pub fn kind(self) -> RawNativeKind {
        self.kind
    }

    /// Every member other than `kind`, in document order: its name and its
    /// text, `None` where it is not a JSON string.
    pub fn members(self) -> impl Iterator<Item = (&'v str, Option<&'v str>)> {
        self.members
            .iter()
            .map(|(name, text)| (name.as_str(), text.as_deref()))
    }

    /// Every member name, `kind` included, in document order.
    pub fn member_names(self) -> impl Iterator<Item = &'v str> {
        let before = self.members.iter().take(self.kind_at);
        let after = self.members.iter().skip(self.kind_at);
        before
            .map(|(name, _)| name.as_str())
            .chain(std::iter::once("kind"))
            .chain(after.map(|(name, _)| name.as_str()))
    }

    /// The member `name` when it is itself a payload object.
    #[must_use]
    #[ix_trace_rs::string_edge]
    pub fn object(self, name: &str) -> Option<RawNative<'v>> {
        self.objects
            .iter()
            .find(|(held, _)| held == name)
            .map(|(_, object)| object.as_raw())
    }
}

impl NativeObject {
    fn as_raw(&self) -> RawNative<'_> {
        RawNative {
            kind: self.kind,
            members: &self.members,
            kind_at: self.kind_at,
            objects: &self.objects,
        }
    }
}

/// One value inside a [`SnapshotValue`].
#[derive(Clone, Copy, Debug)]
pub struct RawValue<'v> {
    arena: &'v SnapshotValue,
    index: usize,
}

/// A `record` value: the identity of its most-specific record type and its
/// fields in document order.
#[derive(Clone, Copy, Debug)]
pub struct RawRecord<'v> {
    arena: &'v SnapshotValue,
    type_identity: &'v str,
    fields: &'v [(String, usize)],
    extra_member: bool,
}

impl<'v> RawRecord<'v> {
    /// The `type` member: the IR node identity of the value's most-specific
    /// record value type.
    #[must_use]
    pub fn type_identity(self) -> &'v str {
        self.type_identity
    }

    /// The `fields` members, in document order.
    pub fn fields(
        self,
    ) -> impl DoubleEndedIterator<Item = (&'v str, RawValue<'v>)> + ExactSizeIterator {
        self.fields.iter().map(move |(name, index)| {
            (
                name.as_str(),
                RawValue {
                    arena: self.arena,
                    index: *index,
                },
            )
        })
    }

    /// Whether the record payload holds a member other than `type` and `fields`.
    #[must_use]
    pub fn has_extra_member(self) -> bool {
        self.extra_member
    }
}

/// The items of a collection value, in document order.
#[derive(Clone, Copy, Debug)]
pub struct RawItems<'v> {
    arena: &'v SnapshotValue,
    items: &'v [usize],
}

impl SnapshotValue {
    /// Rewrite the population every reference of this value names.
    pub(super) fn rename_populations(&mut self, rename: &dyn Fn(&str) -> String) {
        for node in &mut self.nodes {
            if let RawNode::Reference(selected) = node {
                selected.population = PopulationKey::decode(rename(selected.population.as_str()));
            }
        }
    }

    /// A value over an arena of nodes the reader built, rooted at `root`.
    fn from_arena(nodes: Vec<RawNode>, root: usize) -> Self {
        Self { nodes, root }
    }

    fn single(node: RawNode) -> Self {
        Self {
            nodes: vec![node],
            root: 0,
        }
    }

    /// `{"boolean": value}`.
    #[must_use]
    pub fn boolean(value: bool) -> Self {
        Self::single(RawNode::Boolean(value))
    }

    /// `{"integer": "<spelling>"}`.
    #[must_use]
    pub fn integer(spelling: impl Into<String>) -> Self {
        Self::single(RawNode::Integer(spelling.into()))
    }

    /// A native payload object: its `kind` and every other member in
    /// document order, each with its text or `None` where it is not a JSON
    /// string. Admission judges it in the native payload order, so a defective
    /// object is held as read.
    #[must_use]
    pub fn native(kind: RawNativeKind, members: Vec<(String, Option<String>)>) -> Self {
        Self::single(RawNode::Native(NativeObject {
            kind,
            members,
            kind_at: 0,
            objects: Vec::new(),
        }))
    }

    /// A Quantity object over the unit named `unit` and the normalized
    /// Rational `magnitude` (FR-106 "A Quantity value").
    ///
    /// # Errors
    ///
    /// The kernel stop of rendering the magnitude under the caller's bounds.
    pub fn quantity(
        unit: String,
        magnitude: &filament_exact::Rational,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let rational = NativeObject {
            kind: RawNativeKind::Known(NativeKind::Rational),
            kind_at: 0,
            members: vec![
                (
                    "numerator".to_owned(),
                    Some(
                        magnitude
                            .numerator()
                            .to_decimal_text(bounds, storage)?
                            .as_str()
                            .to_owned(),
                    ),
                ),
                (
                    "denominator".to_owned(),
                    Some(
                        magnitude
                            .denominator()
                            .to_decimal_text(bounds, storage)?
                            .as_str()
                            .to_owned(),
                    ),
                ),
            ],
            objects: Vec::new(),
        };
        Ok(Self::single(RawNode::Native(NativeObject {
            kind: RawNativeKind::Known(NativeKind::Quantity),
            kind_at: 0,
            members: vec![
                ("unit".to_owned(), Some(unit)),
                ("magnitude".to_owned(), None),
            ],
            objects: vec![("magnitude".to_owned(), rational)],
        })))
    }

    /// `{"absent": {}}`.
    #[must_use]
    pub fn absent() -> Self {
        Self::single(RawNode::Absent)
    }

    /// `{"reference": {"population": ..., "key": ...}}`.
    #[must_use]
    pub fn reference(reference: SelectedObject) -> Self {
        Self::single(RawNode::Reference(reference))
    }

    /// `{"present": inner}`.
    #[must_use]
    pub fn present(inner: Self) -> Self {
        let mut nodes = inner.nodes;
        let at = nodes.len();
        nodes.push(RawNode::Present(inner.root));
        Self { nodes, root: at }
    }

    /// `{"sequence": [items...]}`.
    #[must_use]
    pub fn sequence(items: Vec<Self>) -> Self {
        Self::collection(CollectionKind::Sequence, items)
    }

    /// `{"<tag>": [items...]}` for the wire tag of `kind` (`sequence`,
    /// `set`, `bag` or `ordered-set`), the items in the given order. A writer
    /// of a `set` or `bag` orders them by encoded bytes in
    /// [`Self::to_json`]; the order given is not the wire order there.
    #[must_use]
    pub fn collection(kind: CollectionKind, items: Vec<Self>) -> Self {
        // The first item's arena is kept as it is (its offset is zero), so a
        // chain of single-item collections builds in linear time.
        let mut items = items.into_iter();
        let (mut nodes, mut roots) = match items.next() {
            Some(first) => (first.nodes, vec![first.root]),
            None => (Vec::new(), Vec::new()),
        };
        for item in items {
            let offset = nodes.len();
            nodes.extend(item.nodes.into_iter().map(|node| node.shifted(offset)));
            roots.push(item.root + offset);
        }
        let at = nodes.len();
        nodes.push(RawNode::Collection { kind, items: roots });
        Self { nodes, root: at }
    }

    /// A nominal `tuple` value with components in declaration order.
    #[must_use]
    pub fn tuple(type_identity: impl Into<String>, items: Vec<Self>) -> Self {
        let mut nodes = Vec::new();
        let mut roots = Vec::with_capacity(items.len());
        for item in items {
            let offset = nodes.len();
            nodes.extend(item.nodes.into_iter().map(|node| node.shifted(offset)));
            roots.push(item.root + offset);
        }
        let at = nodes.len();
        nodes.push(RawNode::Tuple {
            type_identity: Some(type_identity.into()),
            components: Some(roots),
            extra_member: false,
            invalid_components: false,
            invalid_type: false,
        });
        Self { nodes, root: at }
    }

    /// `{"record": {"type": type_identity, "fields": {..}}}`, its fields in
    /// the given order.
    #[must_use]
    pub fn record(type_identity: impl Into<String>, fields: Vec<(String, Self)>) -> Self {
        let mut nodes = Vec::new();
        let mut members = Vec::with_capacity(fields.len());
        for (name, value) in fields {
            let offset = nodes.len();
            nodes.extend(value.nodes.into_iter().map(|node| node.shifted(offset)));
            members.push((name, value.root + offset));
        }
        let at = nodes.len();
        nodes.push(RawNode::Record {
            type_identity: type_identity.into(),
            fields: members,
            extra_member: false,
        });
        Self { nodes, root: at }
    }

    /// `{"variant": {"type": type_identity, "case": case}}`.
    #[must_use]
    pub fn variant(type_identity: impl Into<String>, case: impl Into<String>) -> Self {
        Self::single(RawNode::Variant {
            type_identity: Some(type_identity.into()),
            case: Some(case.into()),
            extra_member: false,
            components: None,
            invalid_components: false,
            invalid_type: false,
            invalid_case: false,
        })
    }

    /// A `variant` value read from a payload that may lack `type` or `case`
    /// or hold another member, which admission refuses in FR-360 item 9's
    /// order.
    #[must_use]
    pub fn variant_payload(
        type_identity: Option<String>,
        case: Option<String>,
        extra_member: bool,
    ) -> Self {
        Self::single(RawNode::Variant {
            type_identity,
            case,
            extra_member,
            components: None,
            invalid_components: false,
            invalid_type: false,
            invalid_case: false,
        })
    }

    /// A data-carrying union value, preserving components in source order.
    #[must_use]
    pub fn variant_with_components(
        type_identity: impl Into<String>,
        case: impl Into<String>,
        components: Vec<Self>,
    ) -> Self {
        let mut nodes = Vec::new();
        let mut roots = Vec::with_capacity(components.len());
        for component in components {
            let offset = nodes.len();
            nodes.extend(component.nodes.into_iter().map(|node| node.shifted(offset)));
            roots.push(component.root + offset);
        }
        let at = nodes.len();
        nodes.push(RawNode::Variant {
            type_identity: Some(type_identity.into()),
            case: Some(case.into()),
            extra_member: false,
            components: Some(roots),
            invalid_components: false,
            invalid_type: false,
            invalid_case: false,
        });
        Self { nodes, root: at }
    }

    /// The root value's form.
    #[must_use]
    pub fn form(&self) -> RawForm<'_> {
        self.at(self.root)
    }

    fn at(&self, index: usize) -> RawForm<'_> {
        match &self.nodes[index] {
            RawNode::NonObject => RawForm::NonObject,
            RawNode::ObjectMembers(names) => RawForm::ObjectMembers(names),
            RawNode::Boolean(value) => RawForm::Boolean(*value),
            RawNode::Integer(spelling) => RawForm::Integer(spelling),
            RawNode::Native(native) => RawForm::Native(native.as_raw()),
            RawNode::Absent => RawForm::Absent,
            RawNode::Present(inner) => RawForm::Present(RawValue {
                arena: self,
                index: *inner,
            }),
            RawNode::Reference(reference) => RawForm::Reference(reference),
            RawNode::Collection { kind, items } => {
                RawForm::Collection(*kind, RawItems { arena: self, items })
            }
            RawNode::Tuple {
                type_identity,
                components,
                extra_member,
                invalid_components,
                invalid_type,
            } => RawForm::Tuple(RawTuple {
                type_identity: type_identity.as_deref(),
                components: components
                    .as_deref()
                    .map(|items| RawItems { arena: self, items }),
                extra_member: *extra_member,
                invalid_components: *invalid_components,
                invalid_type: *invalid_type,
            }),
            RawNode::Record {
                type_identity,
                fields,
                extra_member,
            } => RawForm::Record(RawRecord {
                arena: self,
                type_identity,
                fields,
                extra_member: *extra_member,
            }),
            RawNode::Variant {
                type_identity,
                case,
                extra_member,
                components,
                invalid_components,
                invalid_type,
                invalid_case,
            } => RawForm::Variant(RawVariant {
                type_identity: type_identity.as_deref(),
                case: case.as_deref(),
                extra_member: *extra_member,
                components: components
                    .as_deref()
                    .map(|items| RawItems { arena: self, items }),
                invalid_components: *invalid_components,
                invalid_type: *invalid_type,
                invalid_case: *invalid_case,
            }),
        }
    }
}

/// Structural equality, compared on an explicit heap stack so a value of any
/// depth compares in constant native stack, whatever order its arena was
/// built in. A set or bag compares in any order; a native payload compares by
/// its member spellings. Equality by value, which reads exact numbers under
/// the caller's bounds, is [`SnapshotValue::equals_by`].
impl PartialEq for SnapshotValue {
    fn eq(&self, other: &Self) -> bool {
        let mut interner = HashMap::new();
        let no_type = |_: &str, _: &str| None;
        // Without a kernel context the walk reads no exact number and never
        // stops.
        let left = structure_identity(&mut interner, None, self.form(), &no_type, None);
        let right = structure_identity(&mut interner, None, other.form(), &no_type, None);
        matches!((left, right), (Ok(left), Ok(right)) if left == right)
    }
}

/// The retained sequence of a Text payload under `declared`'s profile
/// (FR-141): the payload itself, or its normalization, as the kernel retains
/// it for a Text of that profile with no length bound.
#[ix_trace_rs::string_edge]
fn retained_text(
    declared: &filament_exact::TextType,
    payload: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, Stop> {
    let unbounded = filament_exact::TextType::new(0, u64::MAX, declared.profile())
        .expect("the length range [0, u64::MAX] is never empty");
    let text = completed(filament_exact::text_from_str(
        payload, &unbounded, bounds, storage,
    ))?;
    Ok(text.retained().to_owned())
}

/// A Quantity object's unit text and exact magnitude, or `None` when it is
/// not one admission reads.
#[ix_trace_rs::string_edge]
fn quantity_identity<'v>(
    native: RawNative<'v>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<(&'v str, filament_exact::Rational)>, Stop> {
    let Some(unit) = native
        .members()
        .find_map(|(name, text)| (name == "unit").then_some(text).flatten())
    else {
        return Ok(None);
    };
    let Some(magnitude) = native.object("magnitude") else {
        return Ok(None);
    };
    match document::quantity_magnitude(magnitude, bounds, storage) {
        Ok(magnitude) => Ok(Some((unit, magnitude))),
        Err(RecordFailure::Record(_)) => Ok(None),
        Err(RecordFailure::Stopped(stop)) => Err(stop),
    }
}

/// A Text object's `text` member, if it is a string.
#[ix_trace_rs::string_edge]
fn text_member(native: RawNative<'_>) -> Option<&str> {
    native
        .members()
        .find_map(|(name, text)| (name == "text").then_some(text).flatten())
}

impl SnapshotValue {
    /// Whether the two values are equal, a value of a declared Text type
    /// comparing by its retained sequence (FR-106-AC-40, FR-141): `declared`
    /// is this value's slot type, `None` where it is not known.
    /// Decimal and Rational forms compare by value, quantities by unit and
    /// magnitude, and Float forms by their exact bits. `field_type` gives the declared type of a
    /// record's field by the record's type identity and the field's name, so
    /// a Text inside a record compares by its retained sequence too.
    pub(super) fn equals_by<'t>(
        &self,
        other: &Self,
        declared: Option<&'t filament_exact::ValueType>,
        field_type: &dyn Fn(&str, &str) -> Option<&'t filament_exact::ValueType>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        Self::forms_equal(
            declared,
            self.form(),
            other.form(),
            field_type,
            bounds,
            storage,
        )
    }

    /// [`Self::equals_by`] over two value forms. Both are reduced to the
    /// identity of their canonical structure in one shared interner, so equal
    /// values get one identity: a `set` and a `bag` sort the identities of
    /// their items (FR-106 "Set, bag and ordered-set values": any order), every
    /// other form keeps its order. The walk keeps its own heap stack, so the
    /// native stack does not grow with document nesting, and costs
    /// O(n log n) in the values read.
    fn forms_equal<'t>(
        declared: Option<&'t filament_exact::ValueType>,
        left: RawForm<'_>,
        right: RawForm<'_>,
        field_type: &dyn Fn(&str, &str) -> Option<&'t filament_exact::ValueType>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        let mut interner = HashMap::new();
        let context = Some((bounds, storage));
        let left = structure_identity(&mut interner, declared, left, field_type, context)?;
        let right = structure_identity(&mut interner, declared, right, field_type, context)?;
        Ok(left == right)
    }
}

/// The identity of `form`'s canonical structure in `interner`: two forms get
/// the same identity exactly when [`SnapshotValue::equals_by`] holds.
fn structure_identity<'t>(
    interner: &mut HashMap<Vec<u8>, u64>,
    declared: Option<&'t filament_exact::ValueType>,
    form: RawForm<'_>,
    field_type: &dyn Fn(&str, &str) -> Option<&'t filament_exact::ValueType>,
    context: Option<(&Bounds, &StorageBudget)>,
) -> Result<u64, Stop> {
    use filament_exact::ValueType;
    enum Task<'a, 't> {
        Read(Option<&'t ValueType>, RawForm<'a>),
        /// Combine the identities of the last `count` values read.
        Combine {
            tag: u8,
            names: Vec<String>,
            count: usize,
            sorted: bool,
        },
    }
    fn text(bytes: &mut Vec<u8>, text: &str) {
        let length = u64::try_from(text.len()).unwrap_or(u64::MAX);
        bytes.extend_from_slice(&length.to_le_bytes());
        bytes.extend_from_slice(text.as_bytes());
    }
    fn intern(interner: &mut HashMap<Vec<u8>, u64>, bytes: Vec<u8>) -> u64 {
        let next = u64::try_from(interner.len()).unwrap_or(u64::MAX);
        *interner.entry(bytes).or_insert(next)
    }
    fn rational(
        bytes: &mut Vec<u8>,
        value: &filament_exact::Rational,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), Stop> {
        text(bytes, &value.numerator().to_decimal_text(bounds, storage)?);
        text(
            bytes,
            &value.denominator().to_decimal_text(bounds, storage)?,
        );
        Ok(())
    }
    let mut work = vec![Task::Read(declared, form)];
    let mut done: Vec<u64> = Vec::new();
    while let Some(task) = work.pop() {
        if let Some((bounds, _)) = context {
            bounds.poll()?;
        }
        match task {
            Task::Combine {
                tag,
                names,
                count,
                sorted,
            } => {
                let at = done.len().saturating_sub(count);
                let mut children = done.split_off(at);
                if sorted {
                    children.sort_unstable();
                }
                let mut bytes = vec![tag];
                for name in &names {
                    text(&mut bytes, name);
                }
                for child in children {
                    bytes.extend_from_slice(&child.to_le_bytes());
                }
                done.push(intern(interner, bytes));
            }
            Task::Read(declared, form) => match form {
                // A defective envelope is never an admitted value, and
                // cannot establish frame equality.
                RawForm::NonObject | RawForm::ObjectMembers(_) => {
                    let mut bytes = vec![b'!'];
                    bytes.extend_from_slice(&interner.len().to_le_bytes());
                    done.push(intern(interner, bytes));
                }
                RawForm::Boolean(held) => done.push(intern(interner, vec![b'b', u8::from(held)])),
                RawForm::Integer(spelling) => {
                    let mut bytes = vec![b'i'];
                    text(&mut bytes, spelling);
                    done.push(intern(interner, bytes));
                }
                RawForm::Native(native) => {
                    let mut bytes = vec![b'n'];
                    match (declared, native.kind, context) {
                        (
                            Some(ValueType::Text(text_type)),
                            RawNativeKind::Known(NativeKind::Text),
                            Some((bounds, storage)),
                        ) => match text_member(native) {
                            Some(held) => {
                                bytes[0] = b't';
                                text(
                                    &mut bytes,
                                    &retained_text(text_type, held, bounds, storage)?,
                                );
                            }
                            // A Text with no `text` member equals nothing, not
                            // even another: its identity is unique.
                            None => {
                                bytes[0] = b'!';
                                bytes.extend_from_slice(&interner.len().to_le_bytes());
                            }
                        },
                        (_, RawNativeKind::Known(NativeKind::Float32 | NativeKind::Float64), _) => {
                            match document::float_payload(native) {
                                Some(value) => {
                                    bytes[0] = b'f';
                                    bytes.push(match value.width() {
                                        filament_exact::IeeeWidth::Binary32 => 32,
                                        filament_exact::IeeeWidth::Binary64 => 64,
                                    });
                                    bytes.extend_from_slice(&value.bits().to_be_bytes());
                                }
                                None => {
                                    bytes[0] = b'!';
                                    bytes.extend_from_slice(&interner.len().to_le_bytes());
                                }
                            }
                        }
                        (_, RawNativeKind::Known(NativeKind::Decimal), Some((bounds, storage))) => {
                            match document::decimal_representation(native, bounds, storage) {
                                Ok(value) => {
                                    // Equal values have one exact rational, whatever
                                    // their scale.
                                    let value = value.to_rational(bounds)?;
                                    bytes[0] = b'D';
                                    rational(&mut bytes, &value, bounds, storage)?;
                                }
                                Err(RecordFailure::Stopped(stop)) => return Err(stop),
                                Err(RecordFailure::Record(_)) => {
                                    bytes[0] = b'!';
                                    bytes.extend_from_slice(&interner.len().to_le_bytes());
                                }
                            }
                        }
                        (
                            _,
                            RawNativeKind::Known(NativeKind::Rational),
                            Some((bounds, storage)),
                        ) => {
                            match document::rational_payload(native, bounds, storage) {
                                // One value whatever its spelling (FR-106 "A
                                // Rational value").
                                Ok(value) => {
                                    bytes[0] = b'Q';
                                    rational(&mut bytes, &value, bounds, storage)?;
                                }
                                Err(RecordFailure::Stopped(stop)) => return Err(stop),
                                Err(RecordFailure::Record(_)) => {
                                    bytes[0] = b'!';
                                    bytes.extend_from_slice(&interner.len().to_le_bytes());
                                }
                            }
                        }
                        (
                            _,
                            RawNativeKind::Known(NativeKind::Quantity),
                            Some((bounds, storage)),
                        ) => {
                            match quantity_identity(native, bounds, storage)? {
                                // One value whatever its magnitude's spelling
                                // (FR-106 "A Quantity value").
                                Some((unit, magnitude)) => {
                                    bytes[0] = b'q';
                                    text(&mut bytes, unit);
                                    rational(&mut bytes, &magnitude, bounds, storage)?;
                                }
                                // A Quantity admission refuses equals nothing.
                                None => {
                                    bytes[0] = b'!';
                                    bytes.extend_from_slice(&interner.len().to_le_bytes());
                                }
                            }
                        }
                        _ => {
                            text(&mut bytes, &format!("{:?}", native.kind));
                            for (name, member) in native.members() {
                                text(&mut bytes, name);
                                match member {
                                    Some(held) => {
                                        bytes.push(1);
                                        text(&mut bytes, held);
                                    }
                                    None => bytes.push(0),
                                }
                            }
                        }
                    }
                    done.push(intern(interner, bytes));
                }
                RawForm::Absent => done.push(intern(interner, vec![b'a'])),
                RawForm::Reference(reference) => {
                    let mut bytes = vec![b'r'];
                    text(&mut bytes, reference.population.as_str());
                    text(&mut bytes, &reference.key);
                    done.push(intern(interner, bytes));
                }
                RawForm::Present(inner) => {
                    // A field's declared type is its bare type: `Option` only
                    // wraps an operation parameter or result.
                    let inner_type = match declared {
                        Some(ValueType::Option(payload)) => Some(payload.payload()),
                        other => other,
                    };
                    work.push(Task::Combine {
                        tag: b'p',
                        names: Vec::new(),
                        count: 1,
                        sorted: false,
                    });
                    work.push(Task::Read(inner_type, inner.form()));
                }
                RawForm::Collection(kind, items) => {
                    let element = match declared {
                        Some(ValueType::Collection(collection)) => Some(collection.element()),
                        _ => None,
                    };
                    let count = items.iter().len();
                    work.push(Task::Combine {
                        tag: b'0' + collection_discriminant(kind),
                        names: Vec::new(),
                        count,
                        sorted: matches!(kind, CollectionKind::Set | CollectionKind::Bag),
                    });
                    // Pushed last-first, so the first item reads first.
                    let items: Vec<_> = items.iter().collect();
                    work.extend(
                        items
                            .into_iter()
                            .rev()
                            .map(|item| Task::Read(element, item.form())),
                    );
                }
                RawForm::Tuple(tuple) => {
                    let items: Vec<_> = tuple
                        .components()
                        .map_or_else(Vec::new, |items| items.iter().collect());
                    let names = vec![
                        tuple.type_identity().unwrap_or("").to_owned(),
                        tuple.has_extra_member().to_string(),
                        tuple.has_invalid_components().to_string(),
                        tuple.has_invalid_type().to_string(),
                    ];
                    let count = items.len();
                    work.push(Task::Combine {
                        tag: b'T',
                        names,
                        count,
                        sorted: false,
                    });
                    work.extend(
                        items
                            .into_iter()
                            .rev()
                            .map(|item| Task::Read(None, item.form())),
                    );
                }
                RawForm::Record(record) => {
                    let mut fields: Vec<_> = record.fields().collect();
                    fields.sort_unstable_by_key(|(left, _)| *left);
                    let names: Vec<String> = std::iter::once(record.type_identity().to_owned())
                        .chain(std::iter::once(record.has_extra_member().to_string()))
                        .chain(fields.iter().map(|(name, _)| (*name).to_owned()))
                        .collect();
                    work.push(Task::Combine {
                        tag: b'R',
                        names,
                        count: fields.len(),
                        sorted: false,
                    });
                    work.extend(fields.into_iter().rev().map(|(name, value)| {
                        Task::Read(field_type(record.type_identity(), name), value.form())
                    }));
                }
                RawForm::Variant(variant) => {
                    let items: Vec<_> = variant
                        .components()
                        .map_or_else(Vec::new, |items| items.iter().collect());
                    let names = vec![
                        variant.type_identity().unwrap_or("").to_owned(),
                        variant.case().unwrap_or("").to_owned(),
                        variant.has_extra_member().to_string(),
                        variant.has_invalid_components().to_string(),
                        variant.has_invalid_identity().to_string(),
                    ];
                    let count = items.len();
                    work.push(Task::Combine {
                        tag: b'V',
                        names,
                        count,
                        sorted: false,
                    });
                    work.extend(
                        items
                            .into_iter()
                            .rev()
                            .map(|item| Task::Read(None, item.form())),
                    );
                }
            },
        }
    }
    // The walk leaves exactly one identity; a malformed stack identifies as 0
    // on both sides, which only a program error could reach.
    Ok(done.pop().unwrap_or(0))
}

fn collection_discriminant(kind: CollectionKind) -> u8 {
    match kind {
        CollectionKind::Sequence => 0,
        CollectionKind::Set => 1,
        CollectionKind::Bag => 2,
        CollectionKind::OrderedSet => 3,
    }
}

impl Eq for SnapshotValue {}

impl RawNode {
    /// This node with every nested index moved up by `offset`.
    fn shifted(self, offset: usize) -> Self {
        match self {
            Self::Present(inner) => Self::Present(inner + offset),
            Self::Collection { kind, items } => Self::Collection {
                kind,
                items: items.into_iter().map(|item| item + offset).collect(),
            },
            Self::Tuple {
                type_identity,
                components,
                extra_member,
                invalid_components,
                invalid_type,
            } => Self::Tuple {
                type_identity,
                components: components
                    .map(|items| items.into_iter().map(|item| item + offset).collect()),
                extra_member,
                invalid_components,
                invalid_type,
            },
            Self::Variant {
                type_identity,
                case,
                extra_member,
                components,
                invalid_components,
                invalid_type,
                invalid_case,
            } => Self::Variant {
                type_identity,
                case,
                extra_member,
                components: components
                    .map(|items| items.into_iter().map(|item| item + offset).collect()),
                invalid_components,
                invalid_type,
                invalid_case,
            },
            Self::Record {
                type_identity,
                fields,
                extra_member,
            } => Self::Record {
                type_identity,
                fields: fields
                    .into_iter()
                    .map(|(name, index)| (name, index + offset))
                    .collect(),
                extra_member,
            },
            other @ (Self::NonObject
            | Self::ObjectMembers(_)
            | Self::Boolean(_)
            | Self::Integer(_)
            | Self::Native(_)
            | Self::Absent
            | Self::Reference(_)) => other,
        }
    }
}

impl<'v> RawValue<'v> {
    /// This value's form.
    #[must_use]
    pub fn form(self) -> RawForm<'v> {
        self.arena.at(self.index)
    }
}

impl<'v> RawItems<'v> {
    /// The items, in order.
    pub fn iter(self) -> impl DoubleEndedIterator<Item = RawValue<'v>> + ExactSizeIterator {
        self.items.iter().map(move |index| RawValue {
            arena: self.arena,
            index: *index,
        })
    }
}

// ---------------------------------------------------------------------------
// Re-derived model view
// ---------------------------------------------------------------------------

/// One re-normalized domain package's effective view, with the reverse
/// `EffectiveId -> DeclarationKey` index admission needs (the forward
/// direction, [`EffectiveView::type_identities`], is a checked package's own
/// input, never admission's own name-first lookup).
#[derive(Debug)]
pub struct ModelView {
    storage: ModelViewStorage,
    provenance: Option<NormalizedModelProvenance>,
    pub(crate) clock_places: std::sync::Arc<super::clock_reference::DeclaredClockPlaces>,
    /// Whether the view is the unit's own source package (FR-569), whose
    /// declarations a snapshot names without an `ix://` scheme.
    source: bool,
}

/// An effective view with its declaration identity and clock tables.
#[derive(Debug)]
pub struct ModelViewData {
    /// The effective view used for model reads.
    pub view: EffectiveView,
    by_effective_id: BTreeMap<EffectiveId, DeclarationKey>,
    pub(crate) clock_declarations:
        Option<super::clock_reference::normalization::ClockDeclarationTable>,
}

#[derive(Debug)]
enum ModelViewStorage {
    Owned(Box<ModelViewData>),
    Retained {
        owners: std::sync::Arc<Vec<NormalizedModel>>,
        index: usize,
    },
}

impl std::ops::Deref for ModelView {
    type Target = ModelViewData;

    fn deref(&self) -> &Self::Target {
        match &self.storage {
            ModelViewStorage::Owned(data) => data,
            ModelViewStorage::Retained { owners, index } => &owners[*index].data,
        }
    }
}

impl ModelView {
    /// `index` was checked against the actual owner selection by StateModel.
    pub(crate) fn retained(
        owners: std::sync::Arc<Vec<NormalizedModel>>,
        index: usize,
    ) -> Option<Self> {
        let owner = owners.get(index)?;
        let clock_places = owner.clock_places.clone();
        let source = owner.source;
        Some(Self {
            storage: ModelViewStorage::Retained { owners, index },
            provenance: None,
            clock_places,
            source,
        })
    }

    /// The view with its reverse type-identity index.
    pub(crate) fn new(view: EffectiveView) -> Self {
        let by_effective_id = view
            .type_identities()
            .iter()
            .map(|(key, effective)| (effective.clone(), key.clone()))
            .collect();
        Self {
            storage: ModelViewStorage::Owned(Box::new(ModelViewData {
                view,
                by_effective_id,
                clock_declarations: Default::default(),
            })),
            provenance: None,
            clock_places: std::sync::Arc::default(),
            source: false,
        }
    }

    /// Whether this is the unit's own source package.
    pub fn is_source(&self) -> bool {
        self.source
    }

    fn type_name(&self, effective: EffectiveId) -> Option<&str> {
        self.by_effective_id
            .get(&effective)
            .map(|key| key.node.as_str())
    }

    pub(crate) fn declaration_key(&self, effective: EffectiveId) -> Option<&DeclarationKey> {
        self.declaration_key_borrowed(&effective)
    }

    pub(crate) fn declaration_key_with_work<E>(
        &self,
        effective: &EffectiveId,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Option<&DeclarationKey>, E> {
        for (candidate, key) in &self.by_effective_id {
            work(1)?;
            if crate::model::key::effective_equal_with_work(candidate, effective, work)? {
                return Ok(Some(key));
            }
        }
        Ok(None)
    }

    pub(crate) fn declaration_key_borrowed(
        &self,
        effective: &EffectiveId,
    ) -> Option<&DeclarationKey> {
        self.by_effective_id.get(effective)
    }

    /// Test-support accessor for the retained-owner integration regressions.
    #[cfg(feature = "test-support")]
    pub fn declaration_key_for_test(&self, effective: &EffectiveId) -> Option<&DeclarationKey> {
        self.declaration_key_borrowed(effective)
    }
}

/// The domain packages a checked package selects: their identities, whose
/// documents the caller supplies, and the source packages the unit's own
/// `object` declarations build (FR-569), which have no document.
#[derive(Clone, Copy, Debug)]
pub struct ModelSelections<'a> {
    selections: &'a [DomainPackageRef],
    sources: &'a [DomainPackage],
    clock_declarations: Option<&'a super::clock_reference::normalization::ClockDeclarationTable>,
}

impl<'a> ModelSelections<'a> {
    /// `selections`, of which those named by a package of `sources` are the
    /// unit's own source packages.
    #[must_use]
    pub fn new(selections: &'a [DomainPackageRef], sources: &'a [DomainPackage]) -> Self {
        Self {
            selections,
            sources,
            clock_declarations: None,
        }
    }

    /// The selected packages, source packages included.
    #[must_use]
    pub fn selections(&self) -> &'a [DomainPackageRef] {
        self.selections
    }

    /// Retain the checked graph's atomic original-declaration table.
    #[must_use]
    pub fn with_clock_declaration_table(
        mut self,
        table: &'a super::clock_reference::normalization::ClockDeclarationTable,
    ) -> Self {
        self.clock_declarations = Some(table);
        self
    }

    fn source(&self, identity: &str) -> Option<&'a DomainPackage> {
        self.sources
            .iter()
            .find(|package| package.model_selection.identity == identity)
    }
}

impl<'a> From<&'a [DomainPackageRef]> for ModelSelections<'a> {
    fn from(selections: &'a [DomainPackageRef]) -> Self {
        Self::new(selections, &[])
    }
}

impl<'a> From<&'a Vec<DomainPackageRef>> for ModelSelections<'a> {
    fn from(selections: &'a Vec<DomainPackageRef>) -> Self {
        Self::new(selections, &[])
    }
}

impl<'a, const N: usize> From<&'a [DomainPackageRef; N]> for ModelSelections<'a> {
    fn from(selections: &'a [DomainPackageRef; N]) -> Self {
        Self::new(selections, &[])
    }
}

/// Re-admit and re-normalize every domain package `model_selections`
/// names (the caller's own `SourceCheckedGraph::model_inputs()`), against the
/// same package input a caller's `compile` already used; a source package
/// has no document and normalizes from its records. See the module doc's
/// design note.
pub(crate) fn model_views<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    packages: &ModelPackageInput,
    limits: ModelNormalizationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<ModelView>, AdmissionFailure> {
    model_views_retaining(
        model_selections,
        packages,
        limits,
        SnapshotProvenance::Omit,
        bounds,
        storage,
    )
}

/// Retain the owners produced by ordinary model preparation, without
/// manufacturing an observation document or normalizing a second time.
#[implements("FR-940-AC-61")]
pub(crate) fn normalized_model_owners<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    packages: &ModelPackageInput,
    limits: ModelNormalizationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<NormalizedModel>, AdmissionFailure> {
    owners_from_views(model_views_retaining(
        model_selections,
        packages,
        limits,
        SnapshotProvenance::Retain,
        bounds,
        storage,
    )?)
}

#[implements("FR-940-AC-61")]
fn owners_from_views(views: Vec<ModelView>) -> Result<Vec<NormalizedModel>, AdmissionFailure> {
    let mut models = Vec::new();
    models
        .try_reserve_exact(views.len())
        .map_err(|_| allocation_failed(views.len().saturating_mul(size_of::<NormalizedModel>())))?;
    for view in views {
        let provenance = view
            .provenance
            .ok_or_else(|| fault("missing-normalization-provenance"))?;
        let ModelViewStorage::Owned(data) = view.storage else {
            return Err(fault("snapshot-owns-normalized-view"));
        };
        models.push(NormalizedModel::from_parts(
            *data,
            provenance,
            view.clock_places,
            view.source,
        ));
    }
    Ok(models)
}

/// The unit bounds on the slots of the composites the selected models
/// declare (FSpec FR-154 "Unit bounds"), for a caller that holds the domain
/// packages and has admitted no observation over them.
#[implements("FR-650-AC-25")]
pub fn composite_bounds<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    packages: &ModelPackageInput,
    limits: ModelNormalizationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<crate::model::state::CompositeBounds, AdmissionFailure> {
    let views = model_views(model_selections, packages, limits, bounds, storage)?;
    Ok(crate::model::state::CompositeBounds::of(
        views.iter().map(|view| &view.view),
        bounds,
        storage,
    )?)
}

#[derive(Clone, Copy)]
enum SnapshotProvenance {
    Omit,
    Retain,
}

#[implements("FR-940-AC-61")]
fn model_views_retaining<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    packages: &ModelPackageInput,
    limits: ModelNormalizationLimits,
    provenance: SnapshotProvenance,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<ModelView>, AdmissionFailure> {
    let model_selections = model_selections.into();
    let mut views = Vec::with_capacity(model_selections.selections.len());
    let mut included_sources = BTreeSet::new();
    for selection in model_selections.selections {
        let source = model_selections.source(&selection.identity);
        let domain_package = match source {
            Some(source) => source.clone(),
            None => {
                let identities = [selection.identity.clone()];
                let admitted = admit_selections(&identities, packages, limits.intake)
                    .map_err(|_| fault("model-reconsistent-admission"))?;
                let Some((package_ref, document)) = admitted.into_iter().next() else {
                    return Err(fault("model-reconsistent-admission"));
                };
                read_domain_package(package_ref, &document, bounds, storage)?
                    .map_err(|_| fault("model-reconsistent-records"))?
            }
        };
        if source.is_some() {
            included_sources.insert(selection.identity.as_str());
        }
        let mut view = normalize_model_view(&domain_package, limits, provenance, bounds, storage)?;
        view.source = source.is_some();
        views.push(view);
    }
    // Source declarations are always part of a checked unit, even when the
    // unit selects no model package (or selects only unrelated model
    // packages). Observation admission still needs their effective views to
    // resolve source-owned clause contexts and declaration names.
    for source in model_selections.sources {
        if !included_sources.insert(source.model_selection.identity.as_str()) {
            continue;
        }
        let mut view = normalize_model_view(source, limits, provenance, bounds, storage)?;
        view.source = true;
        views.push(view);
    }
    let clock_places = std::sync::Arc::new(match model_selections.clock_declarations {
        Some(table) => super::clock_reference::DeclaredClockPlaces::with_declaration_table(table),
        None => super::clock_reference::DeclaredClockPlaces::new(),
    });
    for view in &mut views {
        view.clock_places = clock_places.clone();
        if let Some(table) = model_selections.clock_declarations {
            let ModelViewStorage::Owned(data) = &mut view.storage else {
                return Err(fault("clock-declarations-bind-new-normalized-view"));
            };
            data.clock_declarations = Some(table.clone());
        }
    }
    Ok(views)
}

fn normalize_model_view(
    package: &DomainPackage,
    limits: ModelNormalizationLimits,
    provenance: SnapshotProvenance,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ModelView, AdmissionFailure> {
    match provenance {
        SnapshotProvenance::Omit => {
            normalize_view(package, limits, bounds, storage).map(ModelView::new)
        }
        SnapshotProvenance::Retain => {
            let (view, provenance) = normalize_model_with_provenance(
                package, limits, bounds, storage,
            )
            .map_err(|cause| match cause {
                UnitIntakeCause::Limit(incomplete) => caller_budget_refusal(&incomplete),
                UnitIntakeCause::Invariant => fault("model-reconsistent-normalize"),
                UnitIntakeCause::Stopped(stop) => AdmissionFailure::Stopped(stop),
                UnitIntakeCause::Refused(refusals) => refusals
                    .iter()
                    .find_map(|refusal| {
                        let denial = refusal.cause.stop_record()?;
                        Some(caller_budget_refusal(&denial))
                    })
                    .unwrap_or_else(|| fault("model-reconsistent-normalize")),
            })?;
            let mut view = ModelView::new(view);
            view.provenance = Some(provenance);
            Ok(view)
        }
    }
}

/// The effective view of `package`, normalized again under `limits`.
///
/// A reached ceiling of `ModelNormalizationLimits` is the caller's budget
/// wherever it is read (ADR-014 section 1), so it refuses as the compile path
/// does, naming its setting; any other refusal is a broken invariant, since
/// the same packages already normalized at compile time.
fn normalize_view(
    package: &DomainPackage,
    limits: ModelNormalizationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<EffectiveView, AdmissionFailure> {
    match normalize(package, limits, bounds, storage) {
        NormalizeOutcome::Completed(view) => Ok(view),
        NormalizeOutcome::Stopped(stop) => Err(AdmissionFailure::Stopped(stop)),
        NormalizeOutcome::Incomplete(incomplete) => Err(caller_budget_refusal(&incomplete)),
        NormalizeOutcome::Refused(refusals) => Err(refusals
            .iter()
            .find_map(|refusal| {
                let denial = refusal.cause.stop_record()?;
                Some(caller_budget_refusal(&denial))
            })
            .unwrap_or_else(|| fault("model-reconsistent-normalize"))),
    }
}

/// FR-106 "Document forms": the declaration identity a snapshot's `name`
/// stands for. A name with no `ix://` scheme names a declaration of the
/// unit's own source package, written as the unit writes it; an `ix://` name
/// names a model declaration only, so one that spells a source package's
/// declaration names nothing. Built once per admission, so each name resolves
/// by lookup instead of a scan of every view's records.
pub(crate) struct DeclarationNames<'a> {
    /// `ix://<identity>/` for each source package.
    source_prefixes: Vec<String>,
    /// Every declaration node of every view.
    nodes: BTreeSet<&'a str>,
}

impl<'a> DeclarationNames<'a> {
    pub(crate) fn new(views: &'a [ModelView]) -> Self {
        Self {
            source_prefixes: views
                .iter()
                .filter(|view| view.is_source())
                .map(|view| format!("ix://{}/", view.view.model_selection().identity))
                .collect(),
            nodes: views
                .iter()
                .flat_map(|view| view.view.domain_package().records.iter())
                .map(|record| record.key().node.as_str())
                .collect(),
        }
    }

    /// The scheme of a document `name` is wire text, so this is a string edge.
    #[ix_trace_rs::string_edge]
    pub(crate) fn resolve(&self, name: &str) -> String {
        if name.starts_with("ix://") {
            return if self
                .source_prefixes
                .iter()
                .any(|prefix| name.starts_with(prefix.as_str()))
            {
                format!("unresolved:{name}")
            } else {
                name.to_owned()
            };
        }
        self.source_prefixes
            .iter()
            .map(|prefix| format!("{prefix}{name}"))
            .find(|candidate| self.nodes.contains(candidate.as_str()))
            .unwrap_or_else(|| name.to_owned())
    }
}

/// The one [`ModelView`] whose effective view names `effective`, and the
/// [`DeclarationKey`] it resolves to. `None` when no re-derived view names
/// it -- a broken invariant, since `effective` came from the same checked
/// package these views were re-derived from.
pub(crate) fn view_of(views: &[ModelView], effective: EffectiveId) -> Option<&ModelView> {
    views
        .iter()
        .find(|view| view.declaration_key(effective.clone()).is_some())
}

// ---------------------------------------------------------------------------
// Document validity (FR-056, FR-106 check 1)
// ---------------------------------------------------------------------------

/// FR-106 check 1.3, document validity: the one read of an observation
/// document through `filament-canonical`'s shared reader. A document over the
/// byte limit, one whose read cannot reserve memory, and one holding a number
/// with no exact RFC 8785 spelling (`inexact-integer` or `inexact-number`,
/// with the `document_pointer` of the first such number) refuse here. A number
/// with no finite double is the reader's own refusal, classified from its
/// lexeme: it is named when the reader reaches it, so ahead of an earlier
/// inexact number. Any other refusal of the shared reader (malformed text, a lone
/// surrogate escape, non-UTF-8 bytes, a repeated name) refuses
/// `invalid_runtime_input`/`invalid-value` at the root.
fn check_document_valid(
    read: &Result<filament_canonical::Document, filament_canonical::ReadError>,
    limits: ObservationLimits,
) -> Result<(), AdmissionFailure> {
    match read {
        Ok(document) => {
            if let Some((pointer, inexact, _)) =
                crate::model::intake::first_inexact_number(document.root())
            {
                return Err(refuse(
                    admission_record(Code::NoncanonicalWire, inexact.as_str())
                        .with("document_pointer", pointer.as_str()),
                ));
            }
            Ok(())
        }
        Err(error) => match read_error_refusal(error, limits) {
            Some(refusal) => Err(refusal),
            None => Ok(()),
        },
    }
}

/// [`check_document_valid`]'s refusal for a refusal of the shared reader,
/// or `None` for a refusal this check does not own.
fn read_error_refusal(
    error: &filament_canonical::ReadError,
    limits: ObservationLimits,
) -> Option<AdmissionFailure> {
    match error {
        filament_canonical::ReadError::Limit(limit) => Some(input_bytes_exceeded(
            limits.document_bytes,
            u128::from(limit.required),
        )),
        filament_canonical::ReadError::Allocation { requested } => {
            Some(allocation_failed(*requested))
        }
        // A number with no finite double (`1e400`) is not malformed bytes:
        // it refuses like any other number with no exact RFC 8785 spelling,
        // classified from its lexeme.
        filament_canonical::ReadError::NumberOutOfRange {
            pointer, lexeme, ..
        } => {
            crate::model::intake::out_of_range_number(pointer, lexeme).map(|(pointer, inexact)| {
                refuse(
                    admission_record(Code::NoncanonicalWire, inexact.as_str())
                        .with("document_pointer", pointer.as_str()),
                )
            })
        }
        // Any other refusal of the shared reader settles at the document
        // root before any member is read (FR-106 check 1.3, FR-106-AC-3, AC-32, AC-38).
        filament_canonical::ReadError::Malformed { .. }
        | filament_canonical::ReadError::DuplicateName { .. } => Some(refuse(
            admission_record(Code::InvalidRuntimeInput, "invalid-value")
                .with("document_pointer", ""),
        )),
        _ => None,
    }
}

/// FR-106 check 1.2's refusal: `stage_limit_exceeded`/`input-bytes-exceeded`
/// naming `observation.input_bytes`, its bound and the length reached.
fn input_bytes_exceeded(bound: u64, actual: u128) -> AdmissionFailure {
    refuse(input_bytes_record(bound, actual))
}

fn input_bytes_record(bound: u64, actual: u128) -> AdmissionRecord {
    limit_record(&LimitExceeded::new(
        Setting::ObservationInputBytes,
        bound,
        actual,
    ))
}

/// Carry a reached caller limit as the common FR-286 stop record.
fn caller_budget_refusal(stop: &fsl_foundation::stop_record::StopRecord) -> AdmissionFailure {
    AdmissionFailure::Recorded(stop.clone())
}

/// Project the normalization owner's original denial into the shared
/// admission record without assigning an argument or another budget.
pub fn normalization_limit_record(
    incomplete: &fsl_foundation::stop_record::StopRecord,
) -> fsl_foundation::stop_record::StopRecord {
    incomplete.clone()
}

/// `limit` as an admission refusal: `stage_limit_exceeded` with the limit's
/// cause and its `kind`, `bound`, `actual` and `setting` fields (FR-255
/// Behavior 1).
fn limit_refusal(limit: &LimitExceeded) -> AdmissionFailure {
    refuse(limit_record(limit))
}

fn limit_record(limit: &LimitExceeded) -> AdmissionRecord {
    let mut record = admission_record(Code::StageLimitExceeded, limit.kind().catalog_cause());
    if let Some(fields) = limit.catalog_fields() {
        for (key, value) in fields {
            record.fields.insert(key, value);
        }
    }
    record
}

/// FR-261 Behavior 4: the object and value counts of one document, charged
/// as the reader's tree is walked. `values` counts every value form of the
/// document, nested ones included.
struct ReadSteps {
    limits: ObservationLimits,
    objects: u64,
    values: u64,
}

impl ReadSteps {
    fn new(limits: ObservationLimits) -> Self {
        Self {
            limits,
            objects: 0,
            values: 0,
        }
    }

    /// StepVisit one object: `observation.objects`.
    fn object(&mut self) -> Result<(), AdmissionFailure> {
        self.objects = self.objects.saturating_add(1);
        if self.objects > self.limits.objects_per_document {
            return Err(limit_refusal(&LimitExceeded::new(
                Setting::ObservationObjects,
                self.limits.objects_per_document,
                u128::from(self.objects),
            )));
        }
        Ok(())
    }

    /// StepVisit one value form: `observation.values`.
    fn value(&mut self) -> Result<(), AdmissionFailure> {
        self.values = self.values.saturating_add(1);
        if self.values > self.limits.values_per_document {
            return Err(limit_refusal(&LimitExceeded::new(
                Setting::ObservationValues,
                self.limits.values_per_document,
                u128::from(self.values),
            )));
        }
        Ok(())
    }
}

/// FR-259 B6: reading or encoding the document could not reserve
/// `requested` bytes of memory.
fn allocation_failed(requested: usize) -> AdmissionFailure {
    refuse(allocation_failed_record(requested))
}

/// Preserve an original physically refused allocation as the shared record,
/// with its requested bytes and no configured limit or setting.
#[implements("FR-1040-AC-13")]
pub fn allocation_failed_record(requested: usize) -> AdmissionRecord {
    admission_record(Code::ResourceExhausted, ALLOCATION_FAILED.cause())
        .with("requested", requested.to_string())
}

// ---------------------------------------------------------------------------
// Provisions
// ---------------------------------------------------------------------------

/// The documents a state is read from, keyed by the reference each declares.
pub type DocumentProvision = BTreeMap<DocumentRef, Vec<u8>>;

/// FR-106's snapshot and invocation provisions: maps from document reference
/// to document bytes.
pub struct Provisions<'a> {
    /// The snapshot provision.
    pub snapshots: &'a BTreeMap<DocumentRef, Vec<u8>>,
    /// The invocation provision.
    pub invocations: &'a BTreeMap<DocumentRef, Vec<u8>>,
}

/// FR-109's `Function` selection: admit the one current snapshot's
/// populations (checks 1, 5 to 8, over the snapshot alone -- a function has
/// no clause, so checks 2 to 4, 9 to 11 do not apply) into an
/// [`ObjectEnvironment`], for the caller to resolve each object argument
/// against (FR-109's own `wrong-role-mapping` refusal on an unresolved
/// one).
pub fn admit_current_snapshot<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    types: &TypeEnvironment,
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    provision: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ObjectEnvironment, AdmissionUsage), AdmissionFailure> {
    admit_object_environment(
        model_selections,
        types,
        packages,
        model_limits,
        provision,
        selected,
        limits,
        &[],
        bounds,
        storage,
    )
}

/// [`admit_current_snapshot`] with the effective model views used by that
/// same admission, moved to the caller for subsequent population binding.
/// No model is normalized again when retaining these views.
pub fn admit_current_snapshot_with_views<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    types: &TypeEnvironment,
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    provision: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ObjectEnvironment, AdmissionUsage, Vec<EffectiveView>), AdmissionFailure> {
    admit_current_environment_with_views(
        model_selections,
        types,
        (packages, model_limits),
        (provision, selected, limits),
        &[],
        &[],
        SnapshotProvenance::Omit,
        bounds,
        storage,
    )
    .and_then(|(environment, usage, views)| {
        Ok((
            environment,
            usage,
            views
                .into_iter()
                .map(|view| match view.storage {
                    ModelViewStorage::Owned(data) => Ok(data.view),
                    ModelViewStorage::Retained { .. } => {
                        Err(fault("snapshot-owns-normalized-view"))
                    }
                })
                .collect::<Result<Vec<_>, _>>()?,
        ))
    })
}

/// Admit a current snapshot while retaining each model's actual normalized
/// view, declaration identities and original normalization meter. The
/// provenance is produced during that same admission, without aliases or a
/// second normalization. Identity inspection consumes the existing model's
/// normalization work budget in addition to ordinary snapshot admission.
#[implements("FR-940-AC-61")]
pub fn admit_current_snapshot_with_provenance<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    types: &TypeEnvironment,
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    provision: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ObjectEnvironment, AdmissionUsage, Vec<NormalizedModel>), AdmissionFailure> {
    let (environment, usage, views) = admit_current_environment_with_views(
        model_selections,
        types,
        (packages, model_limits),
        (provision, selected, limits),
        &[],
        &[],
        SnapshotProvenance::Retain,
        bounds,
        storage,
    )?;
    let models = owners_from_views(views)?;
    Ok((environment, usage, models))
}

/// FR-106's `ValueInvariants` selection: admit one current snapshot without
/// selecting a state clause, then return the admitted values and their
/// document identity for FR-366 evaluation.
pub fn admit_value_invariants_snapshot<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    types: &TypeEnvironment,
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    provision: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(Observation, AdmissionUsage), AdmissionFailure> {
    let views = model_views(model_selections, packages, model_limits, bounds, storage)?;
    let read = read_document(DocumentKind::Snapshot, provision, selected, limits, &views)?;
    let snapshot = read
        .as_snapshot()
        .ok_or_else(|| fault("expected-snapshot-document"))?;
    if snapshot.observation != document::ObservationRole::Current {
        return Err(refuse(admission_record(
            Code::WrongSnapshot,
            "wrong-observation",
        )));
    }
    check_model_any(&views, &snapshot.model)?;
    let admitted = document::admit_argument_populations(
        &views,
        types,
        snapshot,
        &read.identity,
        &[],
        &[],
        model_limits.ancestor_steps,
        false,
        bounds,
        storage,
    )?;
    Ok((
        Observation {
            identity: read.identity,
            environment: admitted.environment,
            populations: typed_population_map(admitted.completeness),
            out_of_range: admitted.out_of_range,
        },
        read.usage,
    ))
}

/// FR-652: admit a current snapshot and optional invocation for a
/// no-clause value-invariant selection. Invocation admission reuses FR-106's
/// ordered checks, including check 11, without inventing a clause identity.
#[allow(clippy::too_many_arguments)]
pub fn admit_value_invariant_selection<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    types: &TypeEnvironment,
    operations: &OperationTable,
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    provisions: &Provisions<'_>,
    current_selected: &DocumentRef,
    invocation_selected: Option<&DocumentRef>,
    limits: ObservationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ValueInvariantObservations, AdmissionUsage), AdmissionFailure> {
    let model_selections = model_selections.into();
    let (current, mut usage) = admit_value_invariants_snapshot(
        model_selections,
        types,
        packages,
        model_limits,
        provisions.snapshots,
        current_selected,
        limits,
        bounds,
        storage,
    )?;
    let Some(invocation_selected) = invocation_selected else {
        return Ok((
            ValueInvariantObservations {
                current,
                pre: None,
                post: None,
                invocation: None,
                self_kind: SelfKind::Object,
                receiver_pre: None,
                receiver_post: None,
                parameters: Vec::new(),
                result: None,
            },
            usage,
        ));
    };

    let views = model_views(model_selections, packages, model_limits, bounds, storage)?;
    let invocation_read = read_document(
        DocumentKind::Invocation,
        provisions.invocations,
        invocation_selected,
        limits,
        &views,
    )?;
    let (pre_ref, post_ref) = {
        let invocation = invocation_read
            .as_invocation()
            .ok_or_else(|| fault("expected-invocation-document"))?;
        (invocation.call.pre.clone(), invocation.post.clone())
    };
    let pre_read = read_document(
        DocumentKind::Snapshot,
        provisions.snapshots,
        &pre_ref,
        limits,
        &views,
    )?;
    let post_read = read_document(
        DocumentKind::Snapshot,
        provisions.snapshots,
        &post_ref,
        limits,
        &views,
    )?;
    let preloaded = InvocationDocuments {
        invocation: invocation_read,
        pre: pre_read,
        post: post_read,
    };
    let invocation = preloaded.invocation()?;
    let (context_view, context_key) = document::find_declaration(&views, &invocation.call.context)
        .ok_or_else(|| refuse(admission_record(Code::WrongSnapshot, "wrong-invocation")))?;
    let context = context_view
        .view
        .type_identities()
        .get(&context_key)
        .cloned()
        .ok_or_else(|| fault("unresolved-invocation-context"))?;
    let context_name = invocation.call.context.clone();
    let named = NamedReads {
        current: Vec::new(),
        pre: Vec::new(),
        post: Vec::new(),
    };
    let admitted = admit_invocation_documents(
        &views,
        types,
        context_view,
        &context_name,
        context.clone(),
        OperationSource::Any(operations),
        true,
        &named,
        provisions,
        invocation_selected,
        Some(preloaded),
        limits,
        model_limits.ancestor_steps,
        None,
        bounds,
        storage,
    )?;

    // FR-106 check 11: compare the invocation's snapshots against the
    // resolved operation effect, and check a state machine's contexts.
    let invocation_document = admitted.documents.invocation()?;
    let frame_context = frame::FrameContext {
        views: &views,
        types,
        context_view,
        limits: model_limits,
        effect: admitted.operation.effect(),
        bounds,
        storage,
    };
    let binding = frame_binding(invocation_document);
    let (created, deleted) = frame::enforce(
        &frame_context,
        &binding,
        frame_snapshot(admitted.documents.pre()?),
        frame_snapshot(admitted.documents.post()?),
        &invocation_document.created,
        &invocation_document.deleted,
    )?;
    let _ = (created, deleted);
    if admitted.self_kind == SelfKind::Context {
        frame::enforce_contexts(
            &frame_context,
            context,
            admitted.documents.pre()?,
            admitted.documents.post()?,
        )?;
    }
    usage = usage.merged_with(admitted.usage());
    let pre = Observation {
        identity: admitted.documents.pre.identity.clone(),
        environment: admitted.pre.environment,
        populations: typed_population_map(admitted.pre.completeness),
        out_of_range: admitted.pre.out_of_range,
    };
    let post = Observation {
        identity: admitted.documents.post.identity.clone(),
        environment: admitted.post.environment,
        populations: typed_population_map(admitted.post.completeness),
        out_of_range: admitted.post.out_of_range,
    };
    Ok((
        ValueInvariantObservations {
            current,
            pre: Some(pre),
            post: Some(post),
            invocation: Some(admitted.invocation),
            self_kind: admitted.self_kind,
            receiver_pre: admitted.receiver_pre,
            receiver_post: admitted.receiver_post,
            parameters: admitted.parameters,
            result: admitted.result,
        },
        usage,
    ))
}

/// FR-330: one snapshot of a temporal clause's trace, admitted as
/// [`admit_current_snapshot`] admits it, except that `required`, the
/// populations the clause's `holds` atoms name (FR-391), are required to be
/// complete (FR-106 check 7), repeatedly through their reference fields and
/// relationship ends: a trace over one with no snapshot row is `Incomplete`
/// `incomplete_population`/`missing-required-artifact`, and over one listed
/// but not `complete` is `Incomplete` `incomplete_population`/
/// `incomplete-scope`, as a state clause's observation is.
#[allow(clippy::too_many_arguments)]
pub fn admit_trace_snapshot<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    types: &TypeEnvironment,
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    provision: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    required: &[String],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ObjectEnvironment, AdmissionUsage), AdmissionFailure> {
    admit_current_environment(
        model_selections,
        types,
        (packages, model_limits),
        (provision, selected, limits),
        &[],
        required,
        bounds,
        storage,
    )
}

/// FR-330: admit the selected snapshot bytes directly, without constructing a
/// one-entry provision map. This is the carried-state path, where the caller
/// already owns the bytes and must keep every allocation fallible before its
/// surrounding transaction edits state.
#[implements("FR-350-AC-35", "FR-643-AC-29")]
#[allow(clippy::too_many_arguments)]
pub fn admit_trace_snapshot_bytes<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    types: &TypeEnvironment,
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    bytes: &[u8],
    limits: ObservationLimits,
    required: &[String],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ObjectEnvironment, AdmissionUsage), AdmissionFailure> {
    let views = model_views_retaining(
        model_selections,
        packages,
        model_limits,
        SnapshotProvenance::Omit,
        bounds,
        storage,
    )?;
    let read = document::read_document_bytes(DocumentKind::Snapshot, bytes, limits, &views)?;
    admit_read_current_environment(
        &views,
        types,
        &read,
        &[],
        required,
        model_limits.ancestor_steps,
        false,
        bounds,
        storage,
    )
}

/// FR-098 step 3: a replayed function's object environment, admitted as
/// [`admit_current_snapshot`] admits it, except that the populations holding
/// an object that equals one of the converted `arguments` are required to be
/// complete (FR-106 check 7), repeatedly through their reference fields and
/// relationship ends.
#[allow(clippy::too_many_arguments)]
pub fn admit_object_environment<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    types: &TypeEnvironment,
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    provision: &BTreeMap<DocumentRef, Vec<u8>>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    arguments: &[ObjectReference],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ObjectEnvironment, AdmissionUsage), AdmissionFailure> {
    admit_current_environment(
        model_selections,
        types,
        (packages, model_limits),
        (provision, selected, limits),
        arguments,
        &[],
        bounds,
        storage,
    )
}

/// One current snapshot's object environment, with the populations holding
/// `arguments` and the populations `required` required to be complete.
fn admit_current_environment<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    types: &TypeEnvironment,
    (packages, model_limits): (&ModelPackageInput, ModelNormalizationLimits),
    (provision, selected, limits): (
        &BTreeMap<DocumentRef, Vec<u8>>,
        &DocumentRef,
        ObservationLimits,
    ),
    arguments: &[ObjectReference],
    required: &[String],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ObjectEnvironment, AdmissionUsage), AdmissionFailure> {
    admit_current_environment_with_views(
        model_selections,
        types,
        (packages, model_limits),
        (provision, selected, limits),
        arguments,
        required,
        SnapshotProvenance::Omit,
        bounds,
        storage,
    )
    .map(|(environment, usage, _)| (environment, usage))
}

/// The shared admission core retains the actual normalized views, so callers
/// that bind populations do not repeat the admission's normalization work.
fn admit_current_environment_with_views<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    types: &TypeEnvironment,
    (packages, model_limits): (&ModelPackageInput, ModelNormalizationLimits),
    (provision, selected, limits): (
        &BTreeMap<DocumentRef, Vec<u8>>,
        &DocumentRef,
        ObservationLimits,
    ),
    arguments: &[ObjectReference],
    required: &[String],
    provenance: SnapshotProvenance,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ObjectEnvironment, AdmissionUsage, Vec<ModelView>), AdmissionFailure> {
    let views = model_views_retaining(
        model_selections,
        packages,
        model_limits,
        provenance,
        bounds,
        storage,
    )?;
    let read = read_document(DocumentKind::Snapshot, provision, selected, limits, &views)?;
    let (environment, usage) = admit_read_current_environment(
        &views,
        types,
        &read,
        arguments,
        required,
        model_limits.ancestor_steps,
        false,
        bounds,
        storage,
    )?;
    Ok((environment, usage, views))
}

/// Admit a generated current snapshot against the exact views and type
/// environment retained by its prepared model. Its fields, populations and
/// navigation links go through the original FR-106 document checks.
///
/// # Errors
/// The original document reader's refusal, incompleteness or caller stop.
pub fn admit_prepared_snapshot(
    model: &super::state::StateModel,
    document: &EnvironmentDocument,
    limits: ObservationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ObjectEnvironment, AdmissionUsage), AdmissionFailure> {
    bounds.poll()?;
    let read = document::read_document_bytes(
        DocumentKind::Snapshot,
        document.bytes(),
        limits,
        &model.views,
    )?;
    admit_read_current_environment(
        &model.views,
        &model.types,
        &read,
        &[],
        &[],
        model.ancestor_steps(),
        true,
        bounds,
        storage,
    )
}

fn admit_read_current_environment(
    views: &[ModelView],
    types: &TypeEnvironment,
    read: &document::ReadDocument,
    arguments: &[ObjectReference],
    required: &[String],
    ancestor_steps: u64,
    retain_document_rows: bool,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(ObjectEnvironment, AdmissionUsage), AdmissionFailure> {
    let snapshot = read
        .as_snapshot()
        .ok_or_else(|| fault("expected-snapshot-document"))?;
    if snapshot.observation != document::ObservationRole::Current {
        return Err(refuse(admission_record(
            Code::WrongSnapshot,
            "wrong-observation",
        )));
    }
    check_model_any(views, &snapshot.model)?;
    let admitted = document::admit_argument_populations(
        views,
        types,
        snapshot,
        &read.identity,
        arguments,
        required,
        ancestor_steps,
        retain_document_rows,
        bounds,
        storage,
    )?;
    Ok((admitted.environment, read.usage))
}

/// The document's own `authority` and `identity` labels, when both are present.
pub fn document_reference(bytes: &[u8]) -> Option<DocumentRef> {
    document::reference_of(bytes)
}

/// The supported state-document format declared by a canonical document.
///
/// This reads only the format discriminator and does not admit the body.
pub fn document_format(bytes: &[u8]) -> Option<&'static str> {
    document::format_of(bytes)
}

/// Read the invocation's pre-snapshot reference only when its closed identity
/// matches the authority and identity of the four-label function source reference.
#[implements(
    "FSpec-FR-197-AC-24",
    "FSpec-FR-197-AC-25",
    "FSpec-FR-197-AC-27",
    "FSpec-FR-197-AC-29"
)]
pub fn function_source_pre_reference(
    invocation_bytes: &[u8],
    selected: &InvocationDocumentRef,
    limits: ObservationLimits,
) -> Result<DocumentRef, AdmissionFailure> {
    let invocation = document::read_document_bytes(
        document::DocumentKind::InvocationContext,
        invocation_bytes,
        limits,
        &[],
    )?;
    if !invocation.matches_source_invocation(selected) {
        return Err(source_observation_invalid());
    }
    let call = invocation
        .as_invocation_call()
        .ok_or_else(source_observation_invalid)?;
    if call.pre.authority.trim().is_empty() || call.pre.identity.trim().is_empty() {
        return Err(source_observation_invalid());
    }
    Ok(call.pre.clone())
}

/// Check the selected pre snapshot against the independent request
/// observation. Snapshot identity, role, and optional invocation binding all
/// come from the admitted artifact bytes.
#[implements(
    "FSpec-FR-197-AC-24",
    "FSpec-FR-197-AC-25",
    "FSpec-FR-197-AC-27",
    "FSpec-FR-197-AC-28",
    "FSpec-FR-197-AC-29"
)]
pub fn check_function_source_observation(
    snapshot_bytes: &[u8],
    selected_snapshot: &DocumentRef,
    selected_invocation: &InvocationDocumentRef,
    request_observation: &ObservationIdentity,
    limits: ObservationLimits,
) -> Result<(), AdmissionFailure> {
    let snapshot = document::read_document_bytes(
        document::DocumentKind::Snapshot,
        snapshot_bytes,
        limits,
        &[],
    )?;
    if &snapshot.identity != selected_snapshot {
        return Err(source_observation_invalid());
    }
    let body = snapshot
        .as_snapshot()
        .ok_or_else(source_observation_invalid)?;
    if body.observation != document::ObservationRole::Pre {
        return Err(source_observation_invalid());
    }
    let selected_invocation_identity = DocumentRef {
        authority: selected_invocation.authority.clone(),
        identity: selected_invocation.identity.clone(),
    };
    document::check_snapshot_invocation(body, selected_snapshot, &selected_invocation_identity)
        .map_err(|_| source_observation_invalid())?;
    if request_observation.authority != snapshot.identity.authority
        || request_observation.identity != snapshot.identity.identity
    {
        return Err(source_observation_invalid());
    }
    Ok(())
}

fn source_observation_invalid() -> AdmissionFailure {
    refuse(admission_record(Code::InvalidRuntimeInput, "invalid-value"))
}

/// FR-109's `Function` selection: `type_identity`'s own [`UniverseId`],
/// re-deriving `views` the same way [`admit_current_snapshot`] does (the
/// module doc's design note), for the caller to resolve an object
/// argument's population into the exact same universe admission itself
/// would assign that object.
pub fn population_universe_for<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    type_identity: EffectiveId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<UniverseId, AdmissionFailure> {
    let views = model_views(model_selections, packages, model_limits, bounds, storage)?;
    population_universe(&views, type_identity, bounds, storage)
}

/// The effective identity of the declared type `declaration` and its
/// [`UniverseId`], derived through `population_universe` exactly as
/// [`population_universe_for`] resolves an object argument. `None` when no
/// selected model declares `declaration`.
pub fn declared_type_universe_for<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    declaration: &DeclarationKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<(EffectiveId, UniverseId)>, AdmissionFailure> {
    let views = model_views(model_selections, packages, model_limits, bounds, storage)?;
    let Some(effective) = views
        .iter()
        .find_map(|view| view.view.type_identities().get(declaration).cloned())
    else {
        return Ok(None);
    };
    let universe = population_universe(&views, effective.clone(), bounds, storage)?;
    Ok(Some((effective, universe)))
}

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------

/// FR-106: admit the selected snapshot and invocation documents against
/// `model_selections`/`types` (the caller's own checked graph, re-derived
/// per the module doc's design note) and `clause` (the caller's own
/// selected `check::CheckedStateClause`, read into [`ClauseFacts`] before
/// this call), into one [`AdmittedObservations`] value, or return exactly
/// one [`AdmissionFailure`].
#[allow(clippy::too_many_arguments)]
pub fn admit_observations<'a>(
    model_selections: impl Into<ModelSelections<'a>>,
    types: &TypeEnvironment,
    clause: &ClauseFacts,
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    provisions: &Provisions<'_>,
    selection: &ClauseSelection,
    limits: ObservationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedObservations, AdmissionFailure> {
    let wrong_observation = || refuse(admission_record(Code::WrongSnapshot, "wrong-observation"));
    // Check 2: selection form.
    match (clause.kind, &selection.input) {
        (
            StateClauseKind::Invariant | StateClauseKind::Constraint,
            ClauseSelectionInput::Current { .. },
        )
        | (
            StateClauseKind::Invariant | StateClauseKind::Constraint,
            ClauseSelectionInput::Context { .. },
        )
        | (StateClauseKind::Precondition, ClauseSelectionInput::PreCall { .. })
        | (
            StateClauseKind::Precondition | StateClauseKind::Postcondition,
            ClauseSelectionInput::Invocation { .. },
        ) => {}
        (
            StateClauseKind::Precondition | StateClauseKind::Postcondition,
            ClauseSelectionInput::Current { .. } | ClauseSelectionInput::Context { .. },
        )
        | (
            StateClauseKind::Invariant
            | StateClauseKind::Constraint
            | StateClauseKind::Postcondition,
            ClauseSelectionInput::PreCall { .. },
        )
        | (
            StateClauseKind::Invariant | StateClauseKind::Constraint,
            ClauseSelectionInput::Invocation { .. },
        ) => return Err(wrong_observation()),
    }

    let views = model_views(model_selections, packages, model_limits, bounds, storage)?;
    let selection = &selection.resolved(&views);
    let context_view =
        view_of(&views, clause.context.clone()).ok_or_else(|| fault("unresolved-context-type"))?;
    let context_name = context_view
        .type_name(clause.context.clone())
        .ok_or_else(|| fault("unresolved-context-name"))?
        .to_owned();
    let state_machine = is_state_machine_context(context_view, &context_name);

    // Check 2, by the clause's receiver: a state machine's invariant is
    // selected by `Context` alone, an object type's never is, and a
    // `Current` or `PreCall` selection names a `self` exactly when the
    // receiver is an object.
    let named_self = match &selection.input {
        ClauseSelectionInput::Current { self_object, .. }
        | ClauseSelectionInput::PreCall { self_object, .. } => Some(self_object.is_some()),
        ClauseSelectionInput::Invocation { .. } | ClauseSelectionInput::Context { .. } => None,
    };
    let context_selected = matches!(selection.input, ClauseSelectionInput::Context { .. });
    if (clause.kind == StateClauseKind::Invariant && context_selected != state_machine)
        || named_self.is_some_and(|named| named == state_machine)
    {
        return Err(wrong_observation());
    }

    // A precondition's pre-call observation, selected by `PreCall` or by
    // `Invocation`, and a state machine's invariant on side `pre`, are
    // admitted against this one context.
    // FR-391: the populations the clause names, required (FR-106 check 7)
    // with their closure in the snapshot of the observation each is read at.
    let named = NamedReads::of(&clause.named_populations);
    macro_rules! pre_call_context {
        ($operation:expr, $as_context:expr) => {
            PreCallContext {
                views: &views,
                types,
                context_view,
                context_name: &context_name,
                clause_context: clause.context.clone(),
                state_machine,
                clause: clause.identity.clone(),
                operation: $operation,
                as_context: $as_context,
                ancestor_steps: model_limits.ancestor_steps,
                named: &named.pre,
                read_members: clause.read_members.as_ref(),
            }
        };
    }
    let clause_operation = || -> Result<OperationSource<'_>, AdmissionFailure> {
        clause
            .operation
            .as_ref()
            .map(|operation| OperationSource::Clause(&operation.declaration))
            .ok_or_else(|| fault("clause-declares-no-operation"))
    };

    let admitted = match &selection.input {
        ClauseSelectionInput::Current {
            snapshot,
            anchor,
            self_object,
        } => admit_invariant(
            &views,
            types,
            context_view,
            &context_name,
            clause.identity.clone(),
            provisions,
            snapshot,
            anchor,
            self_object
                .as_ref()
                .ok_or_else(|| fault("object-invariant-names-no-self"))?,
            &named.current,
            clause.read_members.as_ref(),
            limits,
            model_limits.ancestor_steps,
            bounds,
            storage,
        ),
        ClauseSelectionInput::PreCall {
            snapshot,
            self_object,
            parameters,
        } => {
            let context = pre_call_context!(clause_operation()?, false);
            let read = read_document(
                DocumentKind::Snapshot,
                provisions.snapshots,
                snapshot,
                limits,
                &views,
            )?;
            let parameters: Vec<(String, SnapshotValue)> = parameters
                .iter()
                .map(|(name, value)| (name.as_str().to_owned(), value.clone()))
                .collect();
            admit_pre_call(
                &context,
                PreCallInput {
                    call: None,
                    receiver_invocation: None,
                    invocation: None,
                    invocation_usage: AdmissionUsage::default(),
                    pre: read,
                    self_object: self_object.as_ref(),
                    parameters: &parameters,
                },
                bounds,
                storage,
            )
        }
        ClauseSelectionInput::Invocation { invocation } => match clause.kind {
            StateClauseKind::Precondition => admit_pre_call_invocation(
                &pre_call_context!(clause_operation()?, false),
                provisions,
                invocation,
                limits,
                bounds,
                storage,
            ),
            StateClauseKind::Postcondition => admit_operation(
                &views,
                types,
                context_view,
                &context_name,
                clause.identity.clone(),
                clause.context.clone(),
                OperationSource::Clause(
                    &clause
                        .operation
                        .as_ref()
                        .ok_or_else(|| fault("clause-declares-no-operation"))?
                        .declaration,
                ),
                false,
                &named,
                provisions,
                invocation,
                clause.read_members.as_ref(),
                limits,
                model_limits,
                bounds,
                storage,
            ),
            // Check 2 above refused an invariant's `Invocation` selection.
            StateClauseKind::Invariant | StateClauseKind::Constraint => {
                Err(fault("invariant-selected-by-invocation"))
            }
        },
        ClauseSelectionInput::Context { invocation, side } => match side {
            ContextSide::Pre => admit_pre_call_invocation(
                &pre_call_context!(OperationSource::Any(&clause.operations), true),
                provisions,
                invocation,
                limits,
                bounds,
                storage,
            ),
            ContextSide::Post => admit_operation(
                &views,
                types,
                context_view,
                &context_name,
                clause.identity.clone(),
                clause.context.clone(),
                OperationSource::Any(&clause.operations),
                true,
                &named,
                provisions,
                invocation,
                None,
                limits,
                model_limits,
                bounds,
                storage,
            ),
        },
    }?;
    Ok(admitted)
}

/// FR-391 "Evaluation": the populations a clause names, by the observation
/// each is read at. Each is required (FR-106 check 7, "required
/// population") in that observation's snapshot, and so, repeatedly, is every
/// population a reference field of its objects names: one with no snapshot
/// row is `Incomplete` `incomplete_population`/`missing-required-artifact`,
/// and one listed but not `complete` is `Incomplete`
/// `incomplete_population`/`incomplete-scope`.
#[derive(Debug, Default)]
struct NamedReads {
    current: Vec<String>,
    pre: Vec<String>,
    post: Vec<String>,
}

impl NamedReads {
    fn of(named: &[(String, filament_checked::model::observation::Observation)]) -> Self {
        use filament_checked::model::observation::Observation as Read;
        let mut reads = Self::default();
        for (population, observation) in named {
            match observation {
                Read::Current => reads.current.push(population.clone()),
                Read::Pre => reads.pre.push(population.clone()),
                Read::Post => reads.post.push(population.clone()),
            }
        }
        reads
    }
}

// The remainder of this module (document reading, the eleven checks, and
// the frame/delta check) is implemented incrementally; see
// `admit_invariant`/`admit_operation` below.

pub mod document;
mod encode;
mod extents;
pub(crate) mod failure;
pub use failure::observation_admission;
mod field_wire;
mod frame;
mod initial;
mod native_candidate;
pub use native_candidate::{
    admit_native_snapshot, NativeFieldReference, NativeSnapshotCandidate, NativeSnapshotField,
    NativeSnapshotObject, NativeSnapshotPopulation,
};
mod preparation;
pub use preparation::ObservationPreparationError;
mod relationships;
#[cfg(feature = "test-support")]
mod test_support;
mod tree;
mod write;
pub use relationships::{DocumentRelationshipExtent, DocumentRelationshipLink, ModelFacts};
#[cfg(feature = "test-support")]
pub use test_support::{model_views_for_test, ObservationFixtureRefusal};

#[cfg(feature = "test-support")]
pub use document::{
    admit_leaf_for_test, admit_parameters_for_test, RawObject, RawPopulation, RawTypeIdentity,
    References,
};
pub use document::{admit_record_sample, unit_id_named, unit_name_of, ObservationRole};
use document::{read_document, DocumentKind};
pub use encode::ValueEncoder;
pub use extents::{
    BundleKey, BundlePart, BundleRefusal, Keyed, ObservationOrigin, PopulationEnumerationFailure,
    PopulationManifest, RelationshipExtents, ResolveBundle,
};
pub(crate) use initial::origins::{field_origin_rows, install_origins, origin_shadow_rows};
pub(crate) use initial::{
    admit_initial_state, admit_initial_state_scoped, admit_initial_state_scoped_with_clock_shapes,
    admit_initial_state_scoped_with_origins, admit_initial_state_with_origins, observe_state,
    observe_state_with_budget, state_fields, state_reference,
};

/// A simulator's closed state with the same population catalog and recursive
/// reference closure that protocol snapshot admission retains.
pub(crate) fn observe_protocol_state(
    views: &[ModelView],
    types: &TypeEnvironment,
    state: &crate::model::state::ModelState,
    identity: DocumentRef,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Observation, AdmissionFailure> {
    let facts = relationships::model_facts(views, types, bounds, storage)?;
    let mut observation =
        observe_state(views, types, state, identity, Some(&facts), bounds, storage)?;
    let provenance = facts.population_provenance(bounds, storage)?;
    let mut holders = BTreeMap::new();
    for population in observation.populations.keys() {
        for reference in observation
            .environment
            .population_members(population)
            .into_iter()
            .flatten()
        {
            holders.insert(reference.clone(), population.clone());
        }
    }
    let references = holders.keys().cloned().collect();
    let mut edges = BTreeMap::new();
    for (population, objects) in &state.populations {
        let mut targets = Vec::new();
        for object in objects.values() {
            for value in object.fields.values() {
                for target in population_document::map_references(
                    value,
                    |reference| {
                        // observe_state authenticated these run-local places above.
                        // They carry data and create no object-population edge.
                        if crate::model::clock_reference::is_clock_type(reference.object_type()) {
                            return Ok(None);
                        }
                        holders
                            .get(reference)
                            .cloned()
                            .map(Some)
                            .ok_or_else(|| fault("closed-state-reference-has-a-population"))
                    },
                    bounds,
                    storage,
                )?
                .into_iter()
                .flatten()
                {
                    if !targets.contains(&target) {
                        targets.push(target);
                    }
                }
            }
        }
        edges.insert(PopulationKey::decode(population.node.clone()), targets);
    }
    // `observe_state` has already admitted these typed extents. Their
    // reference endpoints resolve through the same current-state holders.
    for extent in &state.extents {
        for instance in &extent.instances {
            let (source, target) = (&instance.source, &instance.target);
            let source = holders
                .get(source)
                .ok_or_else(|| fault("closed-state-relationship-end-has-a-population"))?;
            let target = holders
                .get(target)
                .ok_or_else(|| fault("closed-state-relationship-end-has-a-population"))?;
            for (from, to) in [(source, target), (target, source)] {
                let targets = edges.entry(from.clone()).or_default();
                if !targets.contains(to) {
                    targets.push(to.clone());
                }
            }
        }
    }
    let closures = facts
        .population_identities()
        .map(|seed| {
            let seed = PopulationKey::decode(seed.to_owned());
            let mut closure = vec![seed.clone()];
            let mut next = 0;
            while next < closure.len() {
                let population = &closure[next];
                let targets = edges.get(population).into_iter().flatten().cloned();
                for target in targets {
                    if !closure.contains(&target) {
                        closure.push(target);
                    }
                }
                next += 1;
            }
            (seed, closure)
        })
        .collect();
    observation.environment = observation
        .environment
        .with_references(references)
        .with_population_provenance(provenance)
        .with_population_reference_closures(closures);
    Ok(observation)
}

#[implements("FR-120-AC-29")]

pub(crate) fn observation_facts(
    owner: &crate::model::state::StateModel,
    views: &[ModelView],
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ModelFacts, AdmissionFailure> {
    relationships::model_facts_for_state(owner, views, types, bounds, storage)
}

pub use write::{
    write_environment_candidate, write_environment_document, EnvironmentDocument, EnvironmentLabels,
    EnvironmentModel, EnvironmentObject, EnvironmentPopulation, EnvironmentRelationship,
    EnvironmentRelationshipEnd, EnvironmentRelationshipInstance,
};

#[allow(clippy::too_many_arguments)]
fn admit_invariant(
    views: &[ModelView],
    types: &TypeEnvironment,
    context_view: &ModelView,
    context_name: &str,
    clause: filament_exact::NodeKey,
    provisions: &Provisions<'_>,
    selected: &DocumentRef,
    anchor: &SelectedAnchor,
    self_object: &SelectedObject,
    named: &[String],
    read_members: Option<&BTreeSet<String>>,
    limits: ObservationLimits,
    ancestor_steps: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedObservations, AdmissionFailure> {
    let read = read_document(
        DocumentKind::Snapshot,
        provisions.snapshots,
        selected,
        limits,
        views,
    )?;
    let snapshot = read
        .as_snapshot()
        .ok_or_else(|| fault("expected-snapshot-document"))?;

    // Check 3: observation role and anchor.
    if snapshot.observation != document::ObservationRole::Current {
        return Err(refuse(admission_record(
            Code::WrongSnapshot,
            "wrong-observation",
        )));
    }
    let document_anchor = snapshot
        .anchor
        .as_ref()
        .ok_or_else(|| refuse(admission_record(Code::WrongSnapshot, "wrong-observation")))?;
    // `AnchorKind` derives `PartialEq`; compared directly (SR-750
    // FND-011), never through `as_str()` string equality.
    if document_anchor.kind != anchor.kind || document_anchor.name != anchor.name {
        return Err(refuse(
            admission_record(Code::WrongSnapshot, "wrong-anchor")
                .with(
                    "required",
                    format!("{} {}", anchor.kind.as_str(), anchor.name),
                )
                .with(
                    "supplied",
                    format!("{} {}", document_anchor.kind.as_str(), document_anchor.name),
                ),
        ));
    }

    // Check 4: model.
    check_model(views, context_view, &snapshot.model)?;

    // Check 6-8: populations and values, completeness, closure.
    let environment = document::admit_populations(
        views,
        types,
        snapshot,
        &read.identity,
        Some(self_object.population.as_str()),
        named,
        ancestor_steps,
        read_members,
        bounds,
        storage,
    )?;

    // Check 9: self.
    let self_reference = document::resolve_self(
        views,
        types,
        context_view,
        context_name,
        &environment.environment,
        self_object,
        bounds,
        storage,
    )?;
    let self_population = environment
        .environment
        .population_node(&self_object.population)
        .cloned();

    Ok(AdmittedObservations {
        usage: read.usage,
        clause,
        current: Some(Observation {
            identity: read.identity,
            environment: environment.environment,
            populations: typed_population_map(environment.completeness),
            out_of_range: environment.out_of_range,
        }),
        pre: None,
        post: None,
        self_object: self_reference,
        self_population,
        invocation: None,
        self_kind: SelfKind::Object,
        receiver_pre: None,
        receiver_post: None,
        parameters: Vec::new(),
        value_origins: AdmittedValueOrigins::default(),
        result: None,
        created: Vec::new(),
        deleted: Vec::new(),
    })
}

/// FR-106 check 4: `model` must match `context_view`'s own package model
/// selection -- "the package's model selection for the clause's alias"
/// (`FR-106-admit-snapshots-and-invocations.md:191-193`), never merely some
/// alias of the unit (SR-750 FND-012: matching against every view in
/// `views` would wrongly admit a document bound to a different alias's
/// model in a multi-alias unit).
fn check_model(
    views: &[ModelView],
    context_view: &ModelView,
    model: &document::ModelHeader,
) -> Result<(), AdmissionFailure> {
    let wrong = || {
        refuse(admission_record(
            Code::InvalidModelBinding,
            "wrong-model-selection",
        ))
    };
    // A source type's context names no model of its own: its snapshot names
    // one of the package's domain packages, or none when it selects none.
    if context_view.is_source() {
        return check_model_any(views, model);
    }
    let selection = &context_view.view.model_selection();
    match &model.identity {
        Some(identity) if selection.identity == *identity => Ok(()),
        Some(_) | None => Err(wrong()),
    }
}

/// [`check_model`], over every domain package in `views`: FR-109's `Function`
/// selection (`admit_current_snapshot`) carries no clause alias of its own
/// to scope this check to -- a bare `Function` selection is not `on
/// Alias::Type::op`-shaped -- so it stays scoped to the unit's whole model
/// selection set, as before. A package that selects no domain package
/// admits a document with no `model` member.
fn check_model_any(
    views: &[ModelView],
    model: &document::ModelHeader,
) -> Result<(), AdmissionFailure> {
    let mut domain = views.iter().filter(|view| !view.is_source()).peekable();
    let matches = match &model.identity {
        None => domain.peek().is_none(),
        Some(identity) => domain.any(|view| view.view.model_selection().identity == *identity),
    };
    if matches {
        Ok(())
    } else {
        Err(refuse(admission_record(
            Code::InvalidModelBinding,
            "wrong-model-selection",
        )))
    }
}

/// The three documents FR-106 check 1 read for one invocation: the
/// invocation, then its pre and post snapshots, in that order.
struct InvocationDocuments {
    invocation: document::ReadDocument,
    pre: document::ReadDocument,
    post: document::ReadDocument,
}

impl InvocationDocuments {
    fn invocation(&self) -> Result<&document::InvocationDocument, AdmissionFailure> {
        self.invocation
            .as_invocation()
            .ok_or_else(|| fault("expected-invocation-document"))
    }

    fn pre(&self) -> Result<&document::SnapshotDocument, AdmissionFailure> {
        self.pre
            .as_snapshot()
            .ok_or_else(|| fault("expected-snapshot-document"))
    }

    fn post(&self) -> Result<&document::SnapshotDocument, AdmissionFailure> {
        self.post
            .as_snapshot()
            .ok_or_else(|| fault("expected-snapshot-document"))
    }
}

/// What FR-106 checks 1 and 3 to 10 admit from one invocation.
struct InvocationAdmission<'a> {
    documents: InvocationDocuments,
    pre: document::AdmittedEnvironment,
    post: document::AdmittedEnvironment,
    self_reference: ObjectReference,
    invocation: DocumentRef,
    self_kind: SelfKind,
    receiver_pre: Option<ObjectReference>,
    receiver_post: Option<ObjectReference>,
    /// The operation the invocation names, resolved by check 5.
    operation: &'a OperationDeclaration,
    parameters: Vec<(String, Value)>,
    value_origins: AdmittedValueOrigins,
    result: Option<Value>,
}

fn is_state_machine_context(context_view: &ModelView, context_name: &str) -> bool {
    context_view
        .view
        .domain_package()
        .records
        .iter()
        .any(|record| {
            matches!(
                record,
                crate::model::domain_package::DomainPackageRecord::StateMachine(machine)
                    if machine.key.node == context_name
            )
        })
}

/// Where FR-106 check 5 takes the invocation's operation from.
#[derive(Clone, Copy)]
enum OperationSource<'a> {
    /// The operation the clause names.
    Clause(&'a OperationDeclaration),
    /// Any effective operation of the state machine the invocation's
    /// `context` names, which a state machine's invariant allows, naming no
    /// operation of its own (FSpec FR-208-AC-10).
    Any(&'a OperationTable),
}

/// The clause's receiver as check 5 compares an invocation with it.
struct Receiver<'a> {
    views: &'a [ModelView],
    types: &'a TypeEnvironment,
    context_name: &'a str,
    context: EffectiveId,
    state_machine: bool,
}

impl InvocationAdmission<'_> {
    /// Every document's read usage.
    fn usage(&self) -> AdmissionUsage {
        self.documents
            .invocation
            .usage
            .merged_with(self.documents.pre.usage)
            .merged_with(self.documents.post.usage)
    }
}

/// FR-106 check 9's `self` rule: an object receiver needs an object
/// reference, a state machine's context has none, so its `self` is `null`.
fn wrong_self_kind() -> AdmissionFailure {
    refuse(admission_record(Code::InvalidRuntimeInput, "wrong-value-kind").with("field", "self"))
}

/// FR-106 checks 1 and 3 to 10 over the invocation `selected`, of the
/// operation `source` names, on `context_view`'s type `context_name`.
/// `self` is required in the post snapshot only when `post_self` (a
/// postcondition, SR-750 FND-006).
#[implements("FR-106-AC-85", "FR-106-AC-86", "FR-106-AC-92")]
#[allow(clippy::too_many_arguments)]
fn admit_invocation_documents<'a>(
    views: &[ModelView],
    types: &TypeEnvironment,
    context_view: &ModelView,
    context_name: &str,
    clause_context: EffectiveId,
    source: OperationSource<'a>,
    post_self: bool,
    named: &NamedReads,
    provisions: &Provisions<'_>,
    selected: &DocumentRef,
    preloaded: Option<InvocationDocuments>,
    limits: ObservationLimits,
    ancestor_steps: u64,
    read_members: Option<&BTreeSet<String>>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<InvocationAdmission<'a>, AdmissionFailure> {
    // Check 1: read every selected document -- the invocation, then its
    // pre and post snapshots, in that order -- before any of checks 2 to 5
    // read any of their content (SR-750 FND-005: this must not interleave
    // with check 4/5, which is what admission did before this fix).
    let documents = if let Some(documents) = preloaded {
        documents
    } else {
        let invocation_read = read_document(
            DocumentKind::Invocation,
            provisions.invocations,
            selected,
            limits,
            views,
        )?;
        let (pre_ref, post_ref) = {
            let invocation = invocation_read
                .as_invocation()
                .ok_or_else(|| fault("expected-invocation-document"))?;
            (invocation.call.pre.clone(), invocation.post.clone())
        };
        let pre_read = read_document(
            DocumentKind::Snapshot,
            provisions.snapshots,
            &pre_ref,
            limits,
            views,
        )?;
        let post_read = read_document(
            DocumentKind::Snapshot,
            provisions.snapshots,
            &post_ref,
            limits,
            views,
        )?;
        InvocationDocuments {
            invocation: invocation_read,
            pre: pre_read,
            post: post_read,
        }
    };
    let invocation = documents.invocation()?;
    let pre_snapshot = documents.pre()?;
    let post_snapshot = documents.post()?;

    // Check 3: observation role (pre/post's own anchor is not applicable
    // to an invocation's snapshots).
    if pre_snapshot.observation != document::ObservationRole::Pre
        || post_snapshot.observation != document::ObservationRole::Post
    {
        return Err(refuse(admission_record(
            Code::WrongSnapshot,
            "wrong-observation",
        )));
    }

    // Check 4: model, for each document in the order it was read.
    check_model(views, context_view, &invocation.call.model)?;
    check_model(views, context_view, &pre_snapshot.model)?;
    check_model(views, context_view, &post_snapshot.model)?;

    // Check 5: operation, then the invocation each snapshot names.
    let state_machine = is_state_machine_context(context_view, context_name);
    let (invoked_on, operation) = check_operation(
        &invocation.call,
        &Receiver {
            views,
            types,
            context_name,
            context: clause_context.clone(),
            state_machine,
        },
        source,
        bounds,
        storage,
    )?;
    document::check_snapshot_invocation(
        pre_snapshot,
        &documents.pre.identity,
        &documents.invocation.identity,
    )?;
    document::check_snapshot_invocation(
        post_snapshot,
        &documents.post.identity,
        &documents.invocation.identity,
    )?;

    // Checks 6 to 8: pre's own check 6, then post's, then pre's check 7,
    // then post's, then pre's check 8, then post's -- never fully
    // finishing one snapshot's checks 6 to 8 before starting the other's
    // check 6 (SR-750 FND-005).
    let self_object = invocation.call.self_object.as_ref();
    // FR-106 check 9: `self` is required in the post snapshot only for a
    // postcondition (SR-750 FND-006), never for a `Frame` run, whose
    // operation may delete it.
    let post_range = if post_self {
        limits.post_state
    } else {
        PostStateRange::Refuse
    };
    let read_machine = state_machine.then_some(clause_context.clone());
    let mut pre_values = document::admit_population_values_reading(
        views,
        types,
        pre_snapshot,
        &documents.pre.identity,
        read_machine.clone(),
        PostStateRange::Refuse,
        ancestor_steps,
        read_members,
        bounds,
        storage,
    )?;
    let mut post_values = document::admit_population_values_reading(
        views,
        types,
        post_snapshot,
        &documents.post.identity,
        read_machine,
        post_range,
        ancestor_steps,
        read_members,
        bounds,
        storage,
    )?;
    let pre_self_population =
        self_object.and_then(|object| (!state_machine).then_some(object.population.as_str()));
    let post_self_population = self_object
        .and_then(|object| (!state_machine && post_self).then_some(object.population.as_str()));
    let mut pre_required = document::parameter_populations(
        views,
        types,
        operation,
        &invocation.call.parameters,
        bounds,
        storage,
    )?;
    pre_required.extend(pre_values.read_context_populations());
    pre_required.extend(named.pre.iter().cloned());
    let mut post_required = post_values.read_context_populations();
    post_required.extend(named.post.iter().cloned());
    document::check_population_completeness(
        views,
        types,
        &pre_snapshot.populations,
        &pre_values.completeness,
        pre_self_population,
        &pre_required,
        &pre_values.extents,
        bounds,
        storage,
    )?;
    document::check_population_completeness(
        views,
        types,
        &post_snapshot.populations,
        &post_values.completeness,
        post_self_population,
        &post_required,
        &post_values.extents,
        bounds,
        storage,
    )?;
    document::check_population_closure(
        &pre_snapshot.populations,
        &pre_values.completeness,
        &pre_values.keys_by_population,
        &pre_values.extents,
        &pre_values.clock_references,
    )?;
    document::check_population_closure(
        &post_snapshot.populations,
        &post_values.completeness,
        &post_values.keys_by_population,
        &post_values.extents,
        &post_values.clock_references,
    )?;
    document::check_context_closure(&[&pre_values, &post_values])?;
    let mut subsetting_meter = document::subsetting_meter(ancestor_steps);
    for (snapshot, values) in [(pre_snapshot, &pre_values), (post_snapshot, &post_values)] {
        document::check_population_subsetting(
            views,
            types,
            snapshot,
            values,
            &mut subsetting_meter,
            bounds,
            storage,
        )?;
    }

    // Check 9: self and context.
    let (pre_admitted, post_admitted, self_reference, receiver_pre, receiver_post) =
        if state_machine {
            if self_object.is_some() {
                return Err(wrong_self_kind());
            }
            let receiver_pre = pre_values.attach_read_context(
                context_name,
                &documents.pre.identity,
                selected,
                bounds,
                storage,
            )?;
            let receiver_post = if post_self {
                Some(post_values.attach_read_context(
                    context_name,
                    &documents.post.identity,
                    selected,
                    bounds,
                    storage,
                )?)
            } else {
                None
            };
            let pre_admitted = document::finish_populations(types, pre_values, bounds, storage)?;
            let post_admitted = document::finish_populations(types, post_values, bounds, storage)?;
            let self_reference = receiver_post
                .clone()
                .unwrap_or_else(|| receiver_pre.clone());
            (
                pre_admitted,
                post_admitted,
                self_reference,
                Some(receiver_pre),
                receiver_post,
            )
        } else {
            let pre_admitted = document::finish_populations(types, pre_values, bounds, storage)?;
            let post_admitted = document::finish_populations(types, post_values, bounds, storage)?;
            let self_object = self_object.ok_or_else(wrong_self_kind)?;
            let reference = document::resolve_self(
                views,
                types,
                context_view,
                context_name,
                &pre_admitted.environment,
                self_object,
                bounds,
                storage,
            )?;
            if post_self {
                let _ = document::resolve_self(
                    views,
                    types,
                    context_view,
                    context_name,
                    &post_admitted.environment,
                    self_object,
                    bounds,
                    storage,
                )?;
            }
            (pre_admitted, post_admitted, reference, None, None)
        };

    // Check 10: parameters and result.
    // A reference parameter resolves against the pre snapshot's objects, a
    // reference result against the post snapshot's; either one naming a key
    // absent from its complete population refuses `dangling_reference`
    // (check 8's closure rule, SR-771 FND-001).
    let mut parameter_references =
        document::References::over(views, types, &pre_snapshot.populations, bounds, storage)?;
    let mut result_references =
        document::References::over(views, types, &post_snapshot.populations, bounds, storage)?;
    document::check_untyped_parameters(
        views,
        context_name,
        operation.name(),
        &invocation.call.parameters,
    )?;
    let parameters = document::admit_parameters(
        &mut parameter_references,
        operation,
        &invocation.call.parameters,
    )?;
    document::check_untyped_result(views, context_name, operation.name(), &invocation.result)?;
    let result = document::admit_result(&mut result_references, operation, &invocation.result)?;
    check_argument_bounds(
        views,
        types,
        invoked_on,
        operation,
        &parameters,
        result.as_ref(),
        bounds,
        storage,
    )?;

    let value_origins = AdmittedValueOrigins {
        parameters: parameter_references.parameter_origins,
        result: result_references.result_origins,
    };
    Ok(InvocationAdmission {
        documents,
        pre: pre_admitted,
        post: post_admitted,
        self_reference,
        invocation: selected.clone(),
        self_kind: SelfKind::of(state_machine),
        receiver_pre,
        receiver_post,
        operation,
        parameters,
        value_origins,
        result,
    })
}

/// FSpec FR-154 "Unit bounds": an argument or result an invocation supplies
/// that violates a bound on its parameter or on the operation's result
/// refuses `invalid_runtime_input`/`invalid-value`, naming the parameter
/// (or the result), the constraint, its keyword and bound. `receiver` is the
/// type the operation is invoked on: it and its supertypes declare the
/// parameters and result whose bounds apply.
#[implements("FR-106-AC-85", "FR-106-AC-86")]
fn check_argument_bounds(
    views: &[ModelView],
    types: &TypeEnvironment,
    receiver: EffectiveId,
    operation: &OperationDeclaration,
    parameters: &[(String, Value)],
    result: Option<&Value>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), AdmissionFailure> {
    let member_bounds = crate::model::state::member_bounds(views);
    if member_bounds.is_empty() {
        return Ok(());
    }
    for view in views {
        for record in &view.view.domain_package().records {
            let crate::model::domain_package::DomainPackageRecord::OperationMember(member) = record
            else {
                continue;
            };
            let named =
                crate::model::intake::member_identity_name(&member.owner.node, &member.key.node)
                    == Some(operation.name());
            let declared = named
                && match view.view.type_identities().get(&member.owner) {
                    Some(owner) => types.conforms(&receiver, owner, bounds, storage)?,
                    None => false,
                };
            if !declared {
                continue;
            }
            for (name, value) in parameters {
                let Some(parameter) = member.parameters.iter().find(|parameter| {
                    crate::model::intake::member_identity_name(
                        &member.key.node,
                        &parameter.key.node,
                    ) == Some(name.as_str())
                }) else {
                    continue;
                };
                if let Some(record) = document::unit_bound_refusal(
                    &member_bounds,
                    &parameter.key,
                    value,
                    types,
                    bounds,
                    storage,
                )? {
                    return Err(refuse(
                        record
                            .with("parameter", name.clone())
                            .with("field", name.clone())
                            .with("path", document::parameter_path(name)),
                    ));
                }
            }
            let result_refusal = match result {
                Some(value) => document::unit_bound_refusal(
                    &member_bounds,
                    &member.key,
                    value,
                    types,
                    bounds,
                    storage,
                )?,
                None => None,
            };
            if let Some(record) = result_refusal {
                return Err(refuse(
                    record
                        .with("result", operation.name().to_owned())
                        .with("field", "result")
                        .with("path", document::RESULT_PATH),
                ));
            }
        }
    }
    Ok(())
}

/// What a pre-call admission reads about the selected clause, whether the
/// precondition is selected by `PreCall` or by `Invocation`, or a state
/// machine's invariant by `Context` on side `pre`.
struct PreCallContext<'a> {
    views: &'a [ModelView],
    types: &'a TypeEnvironment,
    context_view: &'a ModelView,
    context_name: &'a str,
    clause_context: EffectiveId,
    state_machine: bool,
    clause: filament_exact::NodeKey,
    operation: OperationSource<'a>,
    /// Whether this is the invariant of a state machine on side `pre`: the
    /// invocation's `parameters` are neither read nor checked.
    as_context: bool,
    ancestor_steps: u64,
    /// The populations the clause names at `pre` (FR-391), required with
    /// the reference parameters'.
    named: &'a [String],
    /// The members the clause reads; `None` requires every declared member.
    read_members: Option<&'a BTreeSet<String>>,
}

/// FR-106 check 5: an invocation's `context` and `operation` against the
/// clause's. For an object receiver they must be the clause's. For a state
/// machine's clause the `context` must be the clause's machine or a
/// specialization of it, and the `operation` the clause's, or for an
/// invariant any effective operation of the machine the `context` names.
/// Returns the operation the invocation names, with the type it is invoked on:
/// the clause's context, or the machine the `context` of a state machine's
/// invocation names.
fn check_operation<'a>(
    call: &document::InvocationCall,
    receiver: &Receiver<'_>,
    source: OperationSource<'a>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(EffectiveId, &'a OperationDeclaration), AdmissionFailure> {
    let wrong_invocation = || refuse(admission_record(Code::WrongSnapshot, "wrong-invocation"));
    if !receiver.state_machine {
        if call.context != receiver.context_name {
            return Err(wrong_invocation());
        }
        return match source {
            OperationSource::Clause(operation) if call.operation == operation.name() => {
                Ok((receiver.context.clone(), operation))
            }
            OperationSource::Clause(_) => Err(wrong_invocation()),
            OperationSource::Any(table) => {
                match table.resolve(
                    receiver.types,
                    receiver.context.clone(),
                    &call.operation,
                    bounds,
                    storage,
                )? {
                    OperationLookup::Declared { operation, .. } => {
                        Ok((receiver.context.clone(), operation))
                    }
                    OperationLookup::Missing | OperationLookup::Ambiguous(_) => {
                        Err(wrong_invocation())
                    }
                }
            }
        };
    }
    let invoked = document::find_declaration(receiver.views, &call.context)
        .and_then(|(view, key)| view.view.type_identities().get(&key).cloned())
        .ok_or_else(wrong_invocation)?;
    if !receiver
        .types
        .conforms(&invoked, &receiver.context, bounds, storage)?
    {
        return Err(wrong_invocation());
    }
    match source {
        OperationSource::Clause(operation) if call.operation == operation.name() => {
            Ok((invoked, operation))
        }
        OperationSource::Clause(_) => Err(wrong_invocation()),
        OperationSource::Any(table) => {
            match table.resolve(
                receiver.types,
                invoked.clone(),
                &call.operation,
                bounds,
                storage,
            )? {
                OperationLookup::Declared { operation, .. } => Ok((invoked, operation)),
                OperationLookup::Missing | OperationLookup::Ambiguous(_) => Err(wrong_invocation()),
            }
        }
    }
}

/// One pre-call observation's documents, already read by check 1: the
/// call half of the invocation that carried it (`None` for a `PreCall`
/// selection) and that invocation's read usage, its pre snapshot, the self
/// object and the parameters.
struct PreCallInput<'a> {
    call: Option<&'a document::InvocationCall>,
    receiver_invocation: Option<&'a DocumentRef>,
    /// The selected invocation's own identity, when one is selected.
    invocation: Option<&'a DocumentRef>,
    invocation_usage: AdmissionUsage,
    pre: document::ReadDocument,
    self_object: Option<&'a SelectedObject>,
    parameters: &'a [(String, SnapshotValue)],
}

/// A precondition selected by `Invocation` (FR-106 "Behavior"): check 1
/// reads the invocation's call half and then its `pre` snapshot, and
/// nothing of its post side -- not its `post` snapshot, `result`,
/// `created` or `deleted` -- and check 11 does not run. The rest is
/// [`admit_pre_call`], the one path a `PreCall` selection takes too, so
/// both admit the same observation. A state machine's invariant on side
/// `pre` reads the same documents and, binding no parameter, not the
/// invocation's `parameters` either.
fn admit_pre_call_invocation(
    context: &PreCallContext<'_>,
    provisions: &Provisions<'_>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedObservations, AdmissionFailure> {
    let invocation_read = read_document(
        if context.as_context {
            DocumentKind::InvocationContext
        } else {
            DocumentKind::InvocationCall
        },
        provisions.invocations,
        selected,
        limits,
        context.views,
    )?;
    let call = invocation_read
        .as_invocation_call()
        .ok_or_else(|| fault("expected-invocation-document"))?;
    let pre_read = read_document(
        DocumentKind::Snapshot,
        provisions.snapshots,
        &call.pre,
        limits,
        context.views,
    )?;
    admit_pre_call(
        context,
        PreCallInput {
            call: Some(call),
            receiver_invocation: Some(selected),
            invocation: Some(&invocation_read.identity),
            invocation_usage: invocation_read.usage,
            pre: pre_read,
            self_object: call.self_object.as_ref(),
            parameters: &call.parameters,
        },
        bounds,
        storage,
    )
}

/// FR-106 checks 3 to 10 over one pre-call observation, read by check 1:
/// the pre snapshot, the self object and the parameters, and for an
/// invocation its own model (check 4) and operation (check 5). Check 11
/// compares a pre and a post snapshot; a pre-call observation has no post
/// side, so it does not run.
#[implements("FR-106-AC-85")]
fn admit_pre_call(
    context: &PreCallContext<'_>,
    input: PreCallInput<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedObservations, AdmissionFailure> {
    let call = input.call;
    let views = context.views;
    let snapshot = input
        .pre
        .as_snapshot()
        .ok_or_else(|| fault("expected-snapshot-document"))?;

    // Check 3: observation role.
    if snapshot.observation != document::ObservationRole::Pre {
        return Err(refuse(admission_record(
            Code::WrongSnapshot,
            "wrong-observation",
        )));
    }

    // Check 4: model, for each document in the order it was read.
    if let Some(call) = call {
        check_model(views, context.context_view, &call.model)?;
    }
    check_model(views, context.context_view, &snapshot.model)?;

    // Check 5: operation.
    let (invoked_on, operation) = match (call, context.operation) {
        (Some(call), source) => check_operation(
            call,
            &Receiver {
                views: context.views,
                types: context.types,
                context_name: context.context_name,
                context: context.clause_context.clone(),
                state_machine: context.state_machine,
            },
            source,
            bounds,
            storage,
        )?,
        (None, OperationSource::Clause(operation)) => (context.clause_context.clone(), operation),
        (None, OperationSource::Any(_)) => return Err(fault("context-selection-names-no-call")),
    };
    if let Some(invocation) = input.invocation {
        document::check_snapshot_invocation(snapshot, &input.pre.identity, invocation)?;
    }

    // Checks 6 to 8, with every declared population a reference parameter
    // names required alongside `self`'s.
    let state_machine = context.state_machine;
    let receiver_identity = input
        .receiver_invocation
        .cloned()
        .unwrap_or_else(|| input.pre.identity.clone());
    let mut values = document::admit_population_values_reading(
        context.views,
        context.types,
        snapshot,
        &input.pre.identity,
        state_machine.then_some(context.clause_context.clone()),
        PostStateRange::Refuse,
        context.ancestor_steps,
        context.read_members,
        bounds,
        storage,
    )?;
    let mut required = if context.as_context {
        Vec::new()
    } else {
        document::parameter_populations(
            context.views,
            context.types,
            operation,
            input.parameters,
            bounds,
            storage,
        )?
    };
    required.extend(values.read_context_populations());
    required.extend(context.named.iter().cloned());
    document::check_population_completeness(
        context.views,
        context.types,
        &snapshot.populations,
        &values.completeness,
        input
            .self_object
            .and_then(|object| (!state_machine).then_some(object.population.as_str())),
        &required,
        &values.extents,
        bounds,
        storage,
    )?;
    document::check_population_closure(
        &snapshot.populations,
        &values.completeness,
        &values.keys_by_population,
        &values.extents,
        &values.clock_references,
    )?;
    document::check_context_closure(&[&values])?;
    document::check_population_subsetting(
        context.views,
        context.types,
        snapshot,
        &values,
        &mut document::subsetting_meter(context.ancestor_steps),
        bounds,
        storage,
    )?;

    // Check 9: self and context.
    let (admitted, self_reference, receiver_pre) = if state_machine {
        if input.self_object.is_some() {
            return Err(wrong_self_kind());
        }
        let reference = values.attach_read_context(
            context.context_name,
            &input.pre.identity,
            &receiver_identity,
            bounds,
            storage,
        )?;
        let admitted = document::finish_populations(context.types, values, bounds, storage)?;
        (admitted, reference.clone(), Some(reference))
    } else {
        let admitted = document::finish_populations(context.types, values, bounds, storage)?;
        let self_object = input.self_object.ok_or_else(wrong_self_kind)?;
        let reference = document::resolve_self(
            context.views,
            context.types,
            context.context_view,
            context.context_name,
            &admitted.environment,
            self_object,
            bounds,
            storage,
        )?;
        (admitted, reference, None)
    };

    // Check 10: parameters, resolved against the pre snapshot. A pre-call
    // observation carries no result, and a state machine's invariant binds
    // no parameter.
    let (parameters, value_origins) = if context.as_context {
        (Vec::new(), AdmittedValueOrigins::default())
    } else {
        let mut references = document::References::over(
            context.views,
            context.types,
            &snapshot.populations,
            bounds,
            storage,
        )?;
        document::check_untyped_parameters(
            context.views,
            context.context_name,
            operation.name(),
            input.parameters,
        )?;
        let parameters = document::admit_parameters(&mut references, operation, input.parameters)?;
        check_argument_bounds(
            context.views,
            context.types,
            invoked_on,
            operation,
            &parameters,
            None,
            bounds,
            storage,
        )?;
        (
            parameters,
            AdmittedValueOrigins {
                parameters: references.parameter_origins,
                result: ReferenceOrigins::default(),
            },
        )
    };

    let usage = input.invocation_usage.merged_with(input.pre.usage);
    let self_population = input
        .self_object
        .and_then(|object| admitted.environment.population_node(&object.population))
        .cloned();
    let observation = Observation {
        identity: input.pre.identity,
        environment: admitted.environment,
        populations: typed_population_map(admitted.completeness),
        out_of_range: admitted.out_of_range,
    };
    let (current, pre) = if context.as_context {
        (Some(observation), None)
    } else {
        (None, Some(observation))
    };
    Ok(AdmittedObservations {
        usage,
        clause: context.clause.clone(),
        current,
        pre,
        post: None,
        self_object: self_reference,
        self_population,
        invocation: input.receiver_invocation.cloned(),
        self_kind: SelfKind::of(state_machine),
        receiver_pre,
        receiver_post: None,
        parameters,
        value_origins,
        result: None,
        created: Vec::new(),
        deleted: Vec::new(),
    })
}

/// A postcondition's invocation, or a state machine's invariant on side
/// `post` (`as_context`): FR-106 checks 1 and 3 to 11. A `Context`
/// selection's observation is the post snapshot alone.
#[allow(clippy::too_many_arguments)]
fn admit_operation(
    views: &[ModelView],
    types: &TypeEnvironment,
    context_view: &ModelView,
    context_name: &str,
    clause_identity: filament_exact::NodeKey,
    clause_context: EffectiveId,
    source: OperationSource<'_>,
    as_context: bool,
    named: &NamedReads,
    provisions: &Provisions<'_>,
    selected: &DocumentRef,
    read_members: Option<&BTreeSet<String>>,
    limits: ObservationLimits,
    model_limits: ModelNormalizationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedObservations, AdmissionFailure> {
    let admitted = admit_invocation_documents(
        views,
        types,
        context_view,
        context_name,
        clause_context.clone(),
        source,
        true,
        named,
        provisions,
        selected,
        None,
        limits,
        model_limits.ancestor_steps,
        read_members,
        bounds,
        storage,
    )?;
    let invocation = admitted.documents.invocation()?;

    // Check 11: frame and delta.
    let frame_context = frame::FrameContext {
        views,
        types,
        context_view,
        limits: model_limits,
        effect: admitted.operation.effect(),
        bounds,
        storage,
    };
    let binding = frame_binding(invocation);
    let (created, deleted) = frame::enforce(
        &frame_context,
        &binding,
        frame_snapshot(admitted.documents.pre()?),
        frame_snapshot(admitted.documents.post()?),
        &invocation.created,
        &invocation.deleted,
    )?;
    // Check 11.6: the pre and the post context of a state machine's clause.
    if admitted.self_kind == SelfKind::Context {
        frame::enforce_contexts(
            &frame_context,
            clause_context,
            admitted.documents.pre()?,
            admitted.documents.post()?,
        )?;
    }

    let self_population = invocation
        .call
        .self_object
        .as_ref()
        .and_then(|object| admitted.pre.environment.population_node(&object.population))
        .cloned();
    let usage = admitted.usage();
    let pre = Observation {
        identity: admitted.documents.pre.identity,
        environment: admitted.pre.environment,
        populations: typed_population_map(admitted.pre.completeness),
        out_of_range: admitted.pre.out_of_range,
    };
    let post = Observation {
        identity: admitted.documents.post.identity,
        environment: admitted.post.environment,
        populations: typed_population_map(admitted.post.completeness),
        out_of_range: admitted.post.out_of_range,
    };
    if as_context {
        return Ok(AdmittedObservations {
            usage,
            clause: clause_identity,
            current: Some(post),
            pre: None,
            post: None,
            self_object: admitted.self_reference,
            self_population: None,
            invocation: Some(admitted.invocation),
            self_kind: admitted.self_kind,
            receiver_pre: None,
            receiver_post: admitted.receiver_post,
            parameters: Vec::new(),
            value_origins: AdmittedValueOrigins::default(),
            result: None,
            created: Vec::new(),
            deleted: Vec::new(),
        });
    }
    Ok(AdmittedObservations {
        usage,
        clause: clause_identity,
        current: None,
        pre: Some(pre),
        post: Some(post),
        self_object: admitted.self_reference,
        self_population,
        invocation: Some(admitted.invocation),
        self_kind: admitted.self_kind,
        receiver_pre: admitted.receiver_pre,
        receiver_post: admitted.receiver_post,
        parameters: admitted.parameters,
        value_origins: admitted.value_origins,
        result: admitted.result,
        created,
        deleted,
    })
}

// ---------------------------------------------------------------------------
// FR-115: an operation frame run over one invocation
// ---------------------------------------------------------------------------

/// FR-115: the selected operation a `Frame` run admits its invocation
/// against, read by the caller off its own checked graph
/// (`SourceCheckedGraph::operation_frame`), as [`ClauseFacts`] is.
pub struct FrameFacts {
    /// The context object type `T` of `M::T::op`.
    pub context: EffectiveId,
    /// The operation's `state`/`frame` node identity (FR-105).
    pub frame: filament_exact::NodeKey,
    /// The operation, resolved as FR-104 resolves a clause's.
    pub operation: OperationFacts,
}

/// The frame facts used by invocation admission, borrowed from their owner.
pub struct BorrowedFrameFacts<'a> {
    /// The selecting context, which can specialize the declaring type.
    pub context: &'a EffectiveId,
    /// The checked structural frame identity.
    pub frame: &'a filament_exact::NodeKey,
    /// The retained declared operation and its typed signature.
    pub operation: &'a OperationDeclaration,
}

impl<'a> From<&'a FrameFacts> for BorrowedFrameFacts<'a> {
    fn from(facts: &'a FrameFacts) -> Self {
        Self {
            context: &facts.context,
            frame: &facts.frame,
            operation: &facts.operation.declaration,
        }
    }
}

/// FR-115: one invocation admitted by FR-106's checks 1 and 3 to 10 for a
/// `Frame` run, holding what check 11 reads. Check 11 itself runs at S6a,
/// through [`Self::check_frame`], in the `ProtocolClause` `evaluate` arm.
pub struct AdmittedInvocation<'t> {
    /// FR-109 Outputs' admission usage over the three documents.
    pub usage: AdmissionUsage,
    /// The frame node identity the invocation was admitted for (the S6a
    /// arm's mismatch check, as [`AdmittedObservations::clause`] is).
    pub frame: filament_exact::NodeKey,
    /// The invocation document's identity.
    pub invocation: DocumentRef,
    /// The pre snapshot's identity.
    pub pre: DocumentRef,
    /// The post snapshot's identity.
    pub post: DocumentRef,
    views: FrameModelViews<'t>,
    types: &'t TypeEnvironment,
    context: EffectiveId,
    model_limits: ModelNormalizationLimits,
    documents: InvocationDocuments,
    operation_contract: OperationContractObservations,
}

enum FrameModelViews<'a> {
    Owned(Vec<ModelView>),
    Prepared(&'a [ModelView]),
}

impl FrameModelViews<'_> {
    fn as_slice(&self) -> &[ModelView] {
        match self {
            Self::Owned(views) => views,
            Self::Prepared(views) => views,
        }
    }
}

/// The operation bindings admitted with a frame invocation, ready for its
/// checked `requires` and `ensures` clauses (FR-702).
#[derive(Debug)]
pub struct OperationContractObservations<O = Observation> {
    /// The invocation's pre-state.
    pub pre: O,
    /// The invocation's post-state.
    pub post: O,
    /// The receiver bound to `self`.
    pub self_reference: ObjectReference,
    /// The receiver's original admitted population, when the invocation has
    /// an explicit population receiver. Never inferred from reference equality.
    pub self_population: Option<NodeKey>,
    /// The operation parameters in declaration order.
    pub parameters: Vec<(String, Value)>,
    /// The operation result, when it declares one.
    pub result: Option<Value>,
    /// Original native parameter/result origins retained by value admission.
    pub value_origins: AdmittedValueOrigins,
}

impl std::fmt::Debug for AdmittedInvocation<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("AdmittedInvocation")
            .field("usage", &self.usage)
            .field("frame", &self.frame)
            .field("invocation", &self.invocation)
            .field("pre", &self.pre)
            .field("post", &self.post)
            .finish_non_exhaustive()
    }
}

/// `snapshot` as check 11 reads it.
fn frame_snapshot(snapshot: &document::SnapshotDocument) -> frame::FrameSnapshot<'_> {
    frame::FrameSnapshot {
        populations: &snapshot.populations,
        relationships: &snapshot.relationships,
    }
}

/// The receiver and the reference arguments of `invocation`, which the
/// frame's receiver-scoped and argument-scoped entries ground in (FR-013).
fn frame_binding(invocation: &document::InvocationDocument) -> frame::FrameBinding<'_> {
    let call = &invocation.call;
    frame::FrameBinding {
        receiver: call.self_object.as_ref(),
        arguments: call
            .parameters
            .iter()
            .filter_map(|(name, value)| match value.form() {
                RawForm::Reference(object) => Some((name.clone(), object)),
                _ => None,
            })
            .collect(),
    }
}

/// FR-115: check 11's result as the thing under test.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FrameVerdict {
    /// Nothing changed outside the frame, and the declared delta agrees.
    Holds,
    /// Check 11's steps 1 to 3 found a change outside the frame.
    Violation(Box<FrameWitness>),
    /// The frame cannot be evaluated over the invocation: check 11's step 4
    /// found a declared delta that disagrees
    /// (`population_delta_mismatch`/`delta-disagreement`), the
    /// conformance walk or frame traversal reached its named limit.
    Refused(AdmissionRecord),
    /// The caller's named search bound was reached before the frame check
    /// completed.
    Stopped(fsl_foundation::stop_record::StopRecord),
}

/// FR-115: the evaluated frame witness, the counterexample a `Frame` run's
/// violation carries (ADR-012 §12.2 Evaluate row).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FrameWitness {
    /// The catalog code: `frame_violation`.
    pub code: Code,
    /// The catalog cause: `unauthorized-change`.
    pub cause: &'static str,
    /// The invocation.
    pub invocation: DocumentRef,
    /// The pre selection.
    pub pre: DocumentRef,
    /// The post selection.
    pub post: DocumentRef,
    /// The population the change is in.
    pub population: PopulationKey,
    /// The change, with the frame permission it was checked against.
    pub change: FrameChange,
}

/// FR-115: one change outside the frame, with the frame permission it was
/// checked against.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FrameChange {
    /// A surviving object's field changed, and reaches no `modifies` entry.
    FieldWrite {
        /// The object's key.
        object: String,
        /// The field's declared name.
        field: String,
        /// The frame's `modifies`.
        modifies: Vec<DeclarationKey>,
    },
    /// An object was created whose type conforms to no `creates` entry.
    Created {
        /// The created object's key.
        object: String,
        /// Its most-specific type.
        type_name: DeclarationKey,
        /// The frame's `creates`.
        creates: Vec<DeclarationKey>,
    },
    /// An object was deleted whose type conforms to no `deletes` entry.
    Deleted {
        /// The deleted object's key.
        object: String,
        /// Its most-specific type.
        type_name: DeclarationKey,
        /// The frame's `deletes`.
        deletes: Vec<DeclarationKey>,
    },
    /// An object's most-specific type changed, which no frame permission
    /// authorizes (FR-151's grants are `modifies`, `creates` and `deletes`).
    Retyped {
        /// The object's key.
        object: String,
        /// Its pre most-specific type.
        pre_type: DeclarationKey,
        /// Its post most-specific type.
        post_type: DeclarationKey,
    },
    /// A relationship instance was added or removed, and the frame's
    /// `modifies` does not name the relationship (FR-115 step 5).
    Link {
        /// The relationship node's key.
        relationship: DeclarationKey,
        /// Whether the instance is in the post extent only or the pre only.
        difference: LinkDifference,
        /// The instance's source end.
        source: SelectedObject,
        /// The instance's target end.
        target: SelectedObject,
        /// The frame's checked `modifies`, in declared order.
        modifies: Vec<DeclarationKey>,
    },
}

/// FR-115: which extent a changed relationship instance is in.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LinkDifference {
    /// The instance is in the post extent and not in the pre extent.
    Added,
    /// The instance is in the pre extent and not in the post extent.
    Removed,
}

impl AdmittedInvocation<'_> {
    /// The pre/post environments and invocation bindings used to evaluate
    /// the operation's checked contract after its frame is checked (FR-702).
    pub fn operation_contract_observations(&self) -> &OperationContractObservations {
        &self.operation_contract
    }

    /// FR-106 check 11 over this invocation with `effect`, the frame the
    /// caller resolved from the compiled package (FSpec FR-013-AC-3: the
    /// request carries no frame), in check 11's order, stopping at the
    /// first finding.
    ///
    /// # Errors
    ///
    /// [`AdmissionFailure::Fault`] for a broken admission invariant, or
    /// [`AdmissionFailure::Stopped`] when the caller's bounds stop the check.
    pub fn check_frame(
        &self,
        effect: &OperationEffect,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<FrameVerdict, AdmissionFailure> {
        let as_fault = |failure: AdmissionFailure| match failure {
            AdmissionFailure::Refused(_) | AdmissionFailure::Incomplete(_) => {
                fault("admitted-invocation-unreadable")
            }
            other @ (AdmissionFailure::Fault(_)
            | AdmissionFailure::Stopped(_)
            | AdmissionFailure::Recorded(_)) => other,
        };
        let context_view = view_of(self.views.as_slice(), self.context.clone())
            .ok_or_else(|| fault("unresolved-context-type"))?;
        let invocation = self.documents.invocation().map_err(as_fault)?;
        let frame_context = frame::FrameContext {
            views: self.views.as_slice(),
            types: self.types,
            context_view,
            limits: self.model_limits,
            effect,
            bounds,
            storage,
        };
        let binding = frame_binding(invocation);
        frame::verdict(
            &frame_context,
            &binding,
            &frame::WitnessDocuments {
                invocation: &self.invocation,
                pre: &self.pre,
                post: &self.post,
            },
            frame_snapshot(self.documents.pre().map_err(as_fault)?),
            frame_snapshot(self.documents.post().map_err(as_fault)?),
            &invocation.created,
            &invocation.deleted,
        )
    }
}

/// FR-115: admit the invocation `selected` for a `Frame` run of `frame`'s
/// operation, by FR-106's checks 1 and 3 to 10. Check 4 compares each
/// document's `model` to the model selection of the view `frame.context`
/// resolves in (the alias `M` of `M::T::op`), and check 5 the invocation's
/// `context` and `operation` to the selected ones. `self` is required in
/// the pre snapshot only, since the operation may delete it.
#[allow(clippy::too_many_arguments)]
#[implements("FR-226-AC-16")]
pub fn admit_frame_invocation<'a, 't>(
    model_selections: impl Into<ModelSelections<'a>>,
    types: &'t TypeEnvironment,
    frame: &FrameFacts,
    packages: &ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    provisions: &Provisions<'_>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedInvocation<'t>, AdmissionFailure> {
    let views = model_views(model_selections, packages, model_limits, bounds, storage)?;
    admit_frame_documents(
        FrameModelViews::Owned(views),
        types,
        frame.into(),
        model_limits,
        provisions,
        selected,
        limits,
        bounds,
        storage,
    )
}

/// Admit a frame invocation using the normalized views retained by its package input.
///
/// # Errors
/// The same invocation or snapshot admission failure as the source route.
#[implements("FR-1039-AC-19")]
pub fn admit_prepared_frame_invocation<'a, 't>(
    model: &'t super::state::StateModel,
    types: &'t TypeEnvironment,
    frame: impl Into<BorrowedFrameFacts<'a>>,
    model_limits: ModelNormalizationLimits,
    provisions: &Provisions<'_>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedInvocation<'t>, AdmissionFailure> {
    admit_frame_documents(
        FrameModelViews::Prepared(&model.views),
        types,
        frame.into(),
        model_limits,
        provisions,
        selected,
        limits,
        bounds,
        storage,
    )
}

fn admit_frame_documents<'t>(
    views: FrameModelViews<'t>,
    types: &'t TypeEnvironment,
    frame: BorrowedFrameFacts<'_>,
    model_limits: ModelNormalizationLimits,
    provisions: &Provisions<'_>,
    selected: &DocumentRef,
    limits: ObservationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedInvocation<'t>, AdmissionFailure> {
    let context_view = view_of(views.as_slice(), frame.context.clone())
        .ok_or_else(|| fault("unresolved-context-type"))?;
    let context_name = context_view
        .type_name(frame.context.clone())
        .ok_or_else(|| fault("unresolved-context-name"))?
        .to_owned();
    let admitted = admit_invocation_documents(
        views.as_slice(),
        types,
        context_view,
        &context_name,
        frame.context.clone(),
        OperationSource::Clause(frame.operation),
        false,
        &NamedReads::default(),
        provisions,
        selected,
        None,
        limits,
        model_limits.ancestor_steps,
        None,
        bounds,
        storage,
    )?;
    let self_population = admitted
        .documents
        .invocation()?
        .call
        .self_object
        .as_ref()
        .and_then(|object| admitted.pre.environment.population_node(&object.population))
        .cloned();
    let usage = admitted.usage();
    let operation_contract = OperationContractObservations {
        pre: Observation {
            identity: admitted.documents.pre.identity.clone(),
            environment: admitted.pre.environment,
            populations: typed_population_map(admitted.pre.completeness),
            out_of_range: admitted.pre.out_of_range,
        },
        post: Observation {
            identity: admitted.documents.post.identity.clone(),
            environment: admitted.post.environment,
            populations: typed_population_map(admitted.post.completeness),
            out_of_range: admitted.post.out_of_range,
        },
        self_reference: admitted.self_reference,
        self_population,
        parameters: admitted.parameters,
        result: admitted.result,
        value_origins: admitted.value_origins,
    };
    Ok(AdmittedInvocation {
        usage,
        frame: frame.frame.clone(),
        invocation: admitted.documents.invocation.identity.clone(),
        pre: admitted.documents.pre.identity.clone(),
        post: admitted.documents.post.identity.clone(),
        views,
        types,
        context: frame.context.clone(),
        model_limits,
        documents: admitted.documents,
        operation_contract,
    })
}

/// `type_identity`'s own [`UniverseId`], the same one
/// `crate::model::normalize` assigned its connected component when it
/// built `views` (`EffectiveView::object_universe_of`) -- not an
/// approximation of it. FR-106 admits objects into an
/// [`ObjectEnvironment`], which identifies objects by `(universe, type,
/// key)`; admission and `fsl_replay::spine::clause` (FR-109's `Function`
/// selection, which resolves an object argument's population the same way
/// admission does) must agree with normalization exactly, or a reference
/// to the same object admitted through a different path would compare
/// unequal (a spurious `foreign_reference`/`DanglingReference`).
/// `pub(crate)`: `fsl_replay::spine::clause` resolves an object argument
/// the same way.
pub(super) fn population_universe(
    views: &[ModelView],
    type_identity: EffectiveId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<UniverseId, AdmissionFailure> {
    let view =
        view_of(views, type_identity.clone()).ok_or_else(|| fault("object-type-unresolved"))?;
    let key = view
        .declaration_key(type_identity)
        .ok_or_else(|| fault("object-type-unresolved"))?;
    let universe = view
        .view
        .object_universe_of(key)
        .ok_or_else(|| fault("object-universe-unresolved"))?;
    match universe.identity(bounds, storage) {
        Ok(identity) => Ok(identity),
        Err(crate::model::normalize::UniverseIdentityError::Stopped(stop)) => {
            Err(AdmissionFailure::Stopped(stop))
        }
        Err(
            crate::model::normalize::UniverseIdentityError::NoRootType
            | crate::model::normalize::UniverseIdentityError::Key(_),
        ) => Err(fault("object-universe-unresolved")),
    }
}

mod helpers {
    use super::*;
    use ix_trace_rs::implements;

    /// An empty `key` is untrusted input, not an internal invariant (SR-750
    /// FND-004 round 2): FR-106 settles it at admission, `invalid_runtime_
    /// input`/`invalid-value` naming `key`, the same cause check 6.5 uses
    /// for any other malformed value.
    pub(crate) fn object_reference(
        views: &[ModelView],
        type_identity: EffectiveId,
        key: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ObjectReference, AdmissionFailure> {
        let universe = population_universe(views, type_identity.clone(), bounds, storage)?;
        object_reference_with_universe(type_identity, key, universe, bounds, storage)
    }

    /// The reference for `type_identity` and `key` when its already-resolved
    /// population universe is `universe`. The key is copied under the
    /// caller's bounds and storage.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(crate) fn object_reference_with_universe(
        type_identity: EffectiveId,
        key: &str,
        universe: UniverseId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ObjectReference, AdmissionFailure> {
        if key.is_empty() {
            return Err(refuse(
                admission_record(Code::InvalidRuntimeInput, "invalid-value").with("field", "key"),
            ));
        }
        let object = ObjectId::construct(key.to_owned(), bounds, storage)?;
        Ok(ObjectReference::construct(
            universe,
            type_identity,
            object,
            bounds,
            storage,
        )?)
    }

    /// Reconstitute an unlisted clock owner in the population's declared
    /// member order. An unconstructible member does not mask a caller stop.
    #[implements("FR-106-AC-73")]
    pub(super) fn recover_clock_owner(
        members: impl IntoIterator<Item = Option<Result<ObjectReference, AdmissionFailure>>>,
        bounds: &Bounds,
    ) -> Result<Option<ObjectReference>, Stop> {
        let mut members = members.into_iter();
        loop {
            bounds.poll()?;
            match members.next() {
                None => return Ok(None),
                Some(Some(Ok(owner))) => return Ok(Some(owner)),
                Some(Some(Err(AdmissionFailure::Stopped(stop)))) => return Err(stop),
                Some(Some(Err(_)) | None) => {}
            }
        }
    }

    pub(crate) fn admission_record(code: Code, cause: &'static str) -> AdmissionRecord {
        super::admission_record(code, cause)
    }

    #[cfg(test)]
    mod reference_key_tests {
        use super::*;
        use filament_exact::{Cancel, CancelCause, OriginalDeclarationKey, PathSegment};
        use fsl_semantics_value::test_context::{context, node_key};
        use ix_trace_rs::trace;

        fn native_inputs() -> (EffectiveId, UniverseId) {
            let (bounds, storage) = context();
            let original = OriginalDeclarationKey::construct(
                "fixture".to_owned(),
                "Cell".to_owned(),
                &bounds,
                &storage,
            )
            .expect("a test declaration key");
            let root = node_key("fixture", vec![PathSegment::Text("Cell".to_owned())], 0)
                .expect("a test node key");
            (
                EffectiveId::construct(None, original, &bounds, &storage).expect("a test type"),
                UniverseId::construct(root, &bounds, &storage).expect("a test universe"),
            )
        }

        #[trace("FR-226-AC-9", "FR-226-AC-13")]
        #[test]
        fn key_is_copied_into_the_reference_and_an_empty_key_is_refused() {
            let (bounds, storage) = context();
            for key in ["plain", "kéy🌱"] {
                let (identity, universe) = native_inputs();
                let reference = object_reference_with_universe(
                    identity.clone(),
                    key,
                    universe.clone(),
                    &bounds,
                    &storage,
                )
                .expect("a nonempty key is admitted");
                assert_eq!(reference.object().as_str(), key);
                assert_eq!(reference.object_type(), &identity);
                assert_eq!(reference.universe(), &universe);
            }
            let (identity, universe) = native_inputs();
            let Err(AdmissionFailure::Refused(record)) =
                object_reference_with_universe(identity, "", universe, &bounds, &storage)
            else {
                panic!("an empty key is refused");
            };
            assert_eq!(record.catalog.cause(), "invalid-value");
            assert_eq!(record.fields.get("field").map(String::as_str), Some("key"));
        }

        #[trace("FR-226-AC-13")]
        #[test]
        fn a_cancelled_caller_stops_the_key_copy_without_a_verdict() {
            let (identity, universe) = native_inputs();
            let (_, storage) = context();
            let cancel = Cancel::new();
            cancel.cancel(CancelCause::Requested);
            let bounds = Bounds::new(crate::value::limits::VALUE_LIMITS_UNLIMITED, cancel);
            let actual =
                object_reference_with_universe(identity, "plain", universe, &bounds, &storage);
            assert!(matches!(
                actual,
                Err(AdmissionFailure::Stopped(Stop::Cancelled { .. }))
            ));
        }
    }
}

#[cfg(all(test, feature = "test-heavy"))]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// `check_document_valid` over one read of `bytes` under the default
    /// limits, as admission makes it.
    fn check(bytes: &[u8]) -> Result<(), AdmissionFailure> {
        let limits = ObservationLimits::default();
        let read = filament_canonical::read(bytes, limits.document_bytes);
        check_document_valid(&read, limits)
    }

    /// FR-106 check 1.3: any text the shared reader refuses (a repeated
    /// member name, a lone surrogate escape, a byte that is not UTF-8, text
    /// that is not JSON) refuses `invalid_runtime_input`/`invalid-value` at
    /// the document root.
    #[trace("TC-465", "FR-106-AC-3")]
    #[test]
    fn the_shared_reader_settles_a_text_it_refuses_at_check_1_3() {
        let invalid_value = || {
            Err(refuse(
                admission_record(Code::InvalidRuntimeInput, "invalid-value")
                    .with("document_pointer", ""),
            ))
        };
        assert_eq!(check(br#"{"a":1,"a":2}"#), invalid_value());
        assert_eq!(check(br#"{"s":"\ud800"}"#), invalid_value());
        assert_eq!(check(b"{\"s\":\"\xC0\"}"), invalid_value());
        assert_eq!(check(b"{\"a\":"), invalid_value());
        assert_eq!(check(b"{} {}"), invalid_value());
    }

    /// FR-056: a number with no finite double refuses `noncanonical_wire` at
    /// its pointer: `1e400` and `-1e400` are `inexact-integer`, `1e-400` is
    /// `inexact-number`.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn a_number_with_no_finite_double_refuses_noncanonical_wire_at_its_pointer() {
        let wide = format!("1{}.5", "0".repeat(400));
        let wide_whole = format!("1{}e-1", "0".repeat(400));
        for (text, cause, pointer) in [
            (r#"{"n":1e400}"#, "inexact-integer", "/n"),
            (r#"{"a":[0,-1e400]}"#, "inexact-integer", "/a/1"),
            ("1e400", "inexact-integer", ""),
            (r#"{"a":{"n":1e-400}}"#, "inexact-number", "/a/n"),
            (r#"{"a":1,"a":2,"n":1e400}"#, "inexact-integer", "/n"),
            ("[1e400", "inexact-integer", "/0"),
            (r#"{"x":[1e-400,1e400]}"#, "inexact-integer", "/x/1"),
            (wide.as_str(), "inexact-number", ""),
            (wide_whole.as_str(), "inexact-integer", ""),
        ] {
            assert_eq!(
                check(text.as_bytes()),
                Err(refuse(
                    admission_record(Code::NoncanonicalWire, cause)
                        .with("document_pointer", pointer)
                )),
                "{text}"
            );
        }
    }

    /// A repeated member name the reader detects before it reaches an
    /// underflowing number is the reader's refusal.
    #[trace("TC-145", "FR-056-AC-2")]
    #[test]
    fn a_repeated_name_before_an_underflow_is_the_readers_refusal() {
        assert_eq!(
            check(br#"{"a":1,"a":2,"n":1e-400}"#),
            Err(refuse(
                admission_record(Code::InvalidRuntimeInput, "invalid-value")
                    .with("document_pointer", "")
            ))
        );
    }

    /// FR-261-AC-2 (TC-733 step 2): on a 512 KiB stack, check 1.3 over a
    /// document holding a value nested 100,000 deep reads the document.
    #[trace("TC-733", "FR-261-AC-2")]
    #[test]
    fn a_document_nested_100_000_deep_is_read_on_content() {
        let outcome = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let depth = 100_000;
                let text = format!("{{\"a\":{}{}}}", "[".repeat(depth), "]".repeat(depth));
                check(text.as_bytes())
            })
            .expect("the test thread spawns")
            .join()
            .expect("the read does not overflow the stack");
        assert_eq!(outcome, Ok(()));
    }

    /// The reader's allocation failure refuses `resource_exhausted`/
    /// `allocation-failed` carrying `requested`, and a byte error is check
    /// 1.2's `input-bytes-exceeded`.
    #[trace("TC-729", "FR-259-AC-5")]
    #[test]
    fn an_allocation_failure_refuses_allocation_failed() {
        let expected = refuse(
            admission_record(Code::ResourceExhausted, "allocation-failed")
                .with("requested", "4096"),
        );
        assert_eq!(
            read_error_refusal(
                &filament_canonical::ReadError::Allocation { requested: 4096 },
                ObservationLimits::default()
            ),
            Some(expected)
        );
    }
}

pub(crate) mod population_document;
pub use population_document::admitted_population_document;
