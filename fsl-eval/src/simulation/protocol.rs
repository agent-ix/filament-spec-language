// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-205, FR-206, FR-210, FR-211, FR-215 and FR-216 (ADR-027):
//! [`ProtocolSystem`], the FR-101 [`TransitionSystem`] of a protocol subject,
//! beside [`ModelSystem`], and its steps' footprints.
//!
//! A protocol state is the model state, the live protocol instances (each
//! with its threads, their binder environments and its parallel instances)
//! and the memory component (ADR-027 PS-8). Its successors are every enabled step of every
//! running thread and every internal step of the memory model; a step
//! settles each thread it moves or creates to its next rest point, so a
//! structural move is never a step (FO-1). An attempt is one FR-120
//! application through the one application function `ModelSystem` uses,
//! over the clauses its `contracts` select (TS-3), and the system reaches
//! memory only through [`MemoryModel`] (SE-1).
//!
//! This system steps `sequence`, `parallel` with its join policies `all`,
//! `any` and `quorum`, `choice`, `repeat`, `check`, `await` with its
//! `timeout`, `attempt`, `send`, `receive`, domain `event`, `commit`,
//! `fence` (SE-5), channel `duplicate` and `lose`, `effect`, `finish`,
//! compensation templates with their `cattempt` and `cend` steps,
//! replicated roles with their `spawn` and `retire` steps, and `activation
//! on each` with its `activate` step and instance bound (ADR-027 §9 steps 3
//! to 5). A protocol that holds any other construct is refused, before any state is built, with
//! `unsupported_construct`/`not-yet-implemented` naming it.

mod access;
mod capacity;
mod channel;
mod compensation;
mod cycle;
mod fairness;
mod footprint;
mod history;
#[cfg(feature = "test-support")]
pub(crate) use history::funded_clause;
pub use history::{LoadBufferingDiagnostics, OwnedDiagnosticStream};
mod identity;
mod memory;
mod package_program;
mod preparation;
mod program;
pub use preparation::ProtocolPreparation;
mod ra;
mod race;
mod reach;
mod record_candidates;
mod recording_view;
mod roles;
mod selection;
mod settle;
mod step_position;
mod steps;
mod tso;
mod wire;

use crate::context::EvalContext;
use filament_checked::model::protocol::{CheckedActivation, CheckedProtocol};
use filament_semantic_value::identity_limits::IdentityLimits;
use ix_trace_rs::implements;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::Arc;

use filament_canonical::{Encode, Error, Sink, Writer};
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{
    Bounds, Integer, NodeKey, ObjectReference, Outcome, PhysicalStop, SemanticStop, Stop,
    StorageBox, StorageBudget, StorageClass, Value, ValueType,
};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::memory::MemoryModelName;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::stop_record::{StopCause, StopRecord};
use fsl_semantics::family::{ClaimExtent, ClassifyFailure};

use crate::fairness::{Constraint, Identity};
use crate::model_subject::{
    AtomStop, C4MaterializedPosition, CapacityBinding, ModelInstance, ProtocolSubject,
};
use crate::simulation::expansion::{Expansion, ExpansionFailure};
use crate::simulation::explore::{InitialStream, TransitionSystem};
use crate::simulation::footprint::Location;
use crate::simulation::key;
use crate::simulation::model::encode::{
    self, map_enc, value_enc, Canonicalizer, Enc, EncOwnership,
};
use crate::simulation::model::{
    verdict, BorrowedPredicateError, BoundedDomain, ClauseEvaluationVerdict, ClauseOutcome,
    FootprintError, ModelEvaluator, ModelFinding, ModelSimState, ModelSystem, Observed,
    TerminalClass, BROKEN,
};
use crate::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use crate::simulation::not_simulated::{check_requires_bound, NotSimulated, RequiresBound};
use crate::simulation::reduction::OfferedReductions;
use crate::simulation::subject::ConstraintError;
use crate::simulation::subject::{Bounded, Cut, InitialStateRefusal, SubjectSystem};
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_semantics::model::observation::Observation;
pub use step_position::protocol_step_position;
use steps::ProtocolExpansion;

pub use self::cycle::clause_step_reads;
pub use access::{
    AccessShape, AttemptInstance, ClassificationMode, InstanceAccess, LoadBufferingShape,
    WeakAccessFailure, WeakAccessShape, WeakAccesses, WeakAttempt,
};
pub use capacity::{capacity_value, Capacities, CapacityRefusal, UnboundCapacity};
pub use cycle::{ClauseStepReads, CycleReads, EffectReads, StepReads};
pub use fairness::{
    protocol_constraints, FairnessOrigin, ProtocolClass, ProtocolFairness, ProtocolFairnessError,
    ProtocolTarget,
};
pub use footprint::{
    visible, AnchorName, ClaimReads, ParallelInstance, ProtocolFootprintError, ProtocolLocation,
};
#[doc(hidden)]
pub use identity::shape as wire_shape;
pub use identity::{
    Actor, BlockedThread, BusinessEffectOccurrence, CarriedComponent, DeliveryIdentity,
    MessageOccurrence, PathStep, PositionAnchor, ProtocolRecommendation, ProtocolTransition,
    ProtocolWireEncode, QueueFlow, RegistrationKey, RestKind, RestPoint, SendOutcome, SendRecord,
    StepKind, ThreadPath, VisibilityRead, WaitCause,
};
pub use memory::{
    Access, CarriedKey, Chosen, FootprintStep, GatedStep, MemoryBranch, MemoryChoice, MemoryModel,
    MemoryStep, MemoryStepId, Read, ReadChoice, Sc, ScComponent, SharedCell, Written,
};
pub use package_program::{
    PackageAttemptContext, PackageControl, PackageJoin, PackageProgramRefusal,
    PackageProtocolProgram, PackageRole,
};
use program::{Program, Rest, Terminal};
pub use ra::{CarriedView, Ra, RaComponent};
pub use race::{AccessRecord, Conflict, DataRace, EarlierKind};
pub use reach::{ReachRefusal, Reachable, ReachedState};
pub use recording_view::{
    RecordingAttemptView, RecordingCaptureView, RecordingCompensationThreadView,
    RecordingRegistrationView,
};
pub use selection::{
    MemorySelection, MemorySelectionRefusal, ResolvedMemory, ResolvedParallel, SubjectMemory,
};
pub use tso::{Buffered, Tso, TsoComponent, DEFAULT_MEMORY_BOUND};
pub use wire::{
    blocked_json, fairness_json, location_json, over_reference, send_record_bytes_with_budget,
    send_record_json, transition_bytes_with_budget, transition_json,
};

/// A construct this protocol system does not step yet.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Unsupported {
    /// A `parallel` whose resolved memory model the system's memory model
    /// does not implement.
    WeakMemory,
    /// A step binder whose record type has no enumeration here: a type with
    /// a field of no finite domain, such as a text type or a map.
    UnenumerableRecord,
    /// A checked package protocol operation this transition program does
    /// not step.
    PackageControl(fsl_package_read::protocol_view::ControlOperation),
    /// A package control's correlation premises have no executable form yet.
    PackageCorrelation,
    /// Authored clause order is unavailable for a nonempty correlation group.
    PackageCorrelationProvenance(filament_contract_model::UnavailableCorrelationProvenance),
    /// A package repeat's loop proof has no executable package form yet.
    PackageRepeatProof,
    /// A package protocol declares a replicated role this program does not
    /// step yet.
    PackageReplicatedRole,
    /// A replicated role has a scope or predicate lifetime without a package form.
    PackageRoleLifetime,
}

impl Unsupported {
    /// The construct, as a diagnostic names it.
    pub fn construct(self) -> &'static str {
        match self {
            Self::WeakMemory => "memory",
            Self::UnenumerableRecord => "step binder of an unenumerable record type",
            Self::PackageControl(_) => "package protocol control",
            Self::PackageCorrelation => "package protocol correlation",
            Self::PackageCorrelationProvenance(cause) => cause.as_str(),
            Self::PackageRepeatProof => "package repeat proof",
            Self::PackageReplicatedRole => "package replicated role",
            Self::PackageRoleLifetime => "package replicated role lifetime",
        }
    }
}

/// Why building a protocol system or one of its initial states failed (FR-205 "Subject").
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ProtocolRefusal {
    /// Canonical identity encoding stopped under the operation allowance.
    #[error(transparent)]
    Encoding(EncodingRefusal),
    /// A package protocol constraint retains its original selection refusal.
    #[error("package node footprint projection failed at {node}: {failure:?}")]
    PackageNodeFootprint {
        /// The admitted package containing the constraint.
        package: String,
        /// The control's static declaration path.
        node: String,
        /// The original selection or projection failure, including its locus.
        failure: Box<fsl_package_read::BareSelectionFailure>,
    },
    /// A package binder's exact type has its original projection refusal.
    #[error("package parameter type projection failed at {node:?}: {failure:?}")]
    PackageParameterType {
        /// The package whose admitted binder is being read.
        package: String,
        /// The admitted binder whose type could not be projected.
        node: filament_contract_model::CheckedNodeId,
        /// The original typed selection or projection refusal.
        failure: Box<fsl_package_read::BareSelectionFailure>,
    },
    /// The request names a protocol that is not a protocol clause of the
    /// package (`invalid_runtime_input`/`invalid-value`).
    #[error("invalid_runtime_input/invalid-value: no protocol {protocol}")]
    UnknownProtocol {
        /// The requested protocol.
        protocol: String,
    },
    /// A static role has no binding, or its binding names a model the role
    /// does not admit (`invalid_runtime_input`/`wrong-role-mapping`).
    #[error("invalid_runtime_input/wrong-role-mapping: role {role}")]
    RoleMapping {
        /// The role.
        role: String,
    },
    /// The subject's capacity binding is refused (FSpec FR-785
    /// "Admission"), or a capacity the clause uses has none.
    #[error(transparent)]
    Capacity(CapacityRefusal),
    /// The `over` object is not an object of its declared type's population
    /// universe (`invalid_runtime_input`/`invalid-value`).
    #[error("invalid_runtime_input/invalid-value: {parameter} bound to {object}")]
    OverBinding {
        /// The `over` parameter.
        parameter: String,
        /// The object, by its universe key.
        object: String,
    },
    /// A replicated role's population has no finite universe
    /// (`invalid_runtime_input`/`invalid-value`).
    #[error("invalid_runtime_input/invalid-value: role {role} has no population universe")]
    RolePopulation {
        /// The replicated role.
        role: String,
    },
    /// The subject's resolved memory models do not resolve the protocol's
    /// outermost `parallel` controls (`invalid_runtime_input`/
    /// `invalid-value`).
    #[error(transparent)]
    Memory(MemorySelectionRefusal),
    /// The EN-1 pre-check found an access shape that is not one access
    /// under its weak model, or a weak `parallel` whose join is not `all`
    /// (FR-219, FR-220): the item settles V-8 `WeakAccessShape`.
    #[error("unsupported: weak-access-shape at {}", .0.site)]
    WeakAccessShape(Box<WeakAccessShape>),
    /// The protocol holds a construct this system does not step
    /// (`unsupported_construct`/`not-yet-implemented`).
    #[error("unsupported_construct/not-yet-implemented: {}", .0.construct())]
    Unsupported(Unsupported),
    /// A constraint of a node in a weak `parallel` reads through a form
    /// FSpec FR-383 gives no footprint rule, so the model locations it reads
    /// cannot be told (`unsupported_construct`/`not-yet-implemented`).
    #[error("unsupported_construct/not-yet-implemented: the constraint of node {node}: {refusal}")]
    NodeFootprint {
        /// The node, by its static declaration path.
        node: String,
        /// Why its reads have no footprint.
        refusal: fsl_semantics::model::footprint::FootprintRefusal,
    },
    /// The typed stop from a protocol construction boundary.
    #[error("package protocol construction stopped ({})", .0.cause.as_str())]
    Stopped(StopRecord),
    /// A native allocation failed while constructing the protocol.
    #[error(
        "allocation failed while constructing the protocol (requested {requested_bytes} bytes)"
    )]
    Allocation {
        /// The measured request that failed.
        requested_bytes: usize,
    },
    /// An invariant of the checked protocol broke.
    #[error("the protocol system broke invariant {0:?}")]
    Fault(InternalFault),
    /// A catalogued expansion fault, preserved from its owner.
    #[error("protocol construction fault: {0:?}")]
    CatalogFault(filament_semantic_value::catalog::CatalogCode),
}

impl ProtocolRefusal {
    pub(crate) fn fault(invariant: &'static str) -> Self {
        Self::Fault(InternalFault::new("protocol-simulation", invariant))
    }

    pub(crate) fn from_kernel_stop(stop: Stop) -> Self {
        let setting = match &stop {
            Stop::ValueLimit { limit, .. } => fsl_foundation::stop_record::limit_setting(*limit),
            Stop::Physical(PhysicalStop::WorkspaceLimit { class, .. }) => match class {
                StorageClass::Workspace => "storage.workspace_bytes",
                StorageClass::Builder => "storage.builder_bytes",
                StorageClass::Pending => "storage.session_bytes",
                StorageClass::Retained => "storage.retained_bytes",
                StorageClass::Cache => "storage.cache_bytes",
            },
            _ => "storage.session_bytes",
        };
        match StopRecord::from_kernel(stop, setting) {
            Ok(record) => Self::Stopped(record),
            Err(fsl_foundation::stop_record::NotAStop(Stop::Physical(
                PhysicalStop::Allocation { requested_bytes },
            ))) => Self::Allocation { requested_bytes },
            Err(_) => Self::fault("a-protocol-stop-is-a-canonical-stop"),
        }
    }

    /// The refusal's catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::Encoding(EncodingRefusal::Limit(_)) => Code::StageLimitExceeded,
            Self::Encoding(EncodingRefusal::Allocation { .. }) => Code::ResourceExhausted,
            Self::Encoding(EncodingRefusal::NoEncoding(_)) => Code::InvalidRuntimeInput,
            Self::PackageParameterType { failure, .. }
            | Self::PackageNodeFootprint { failure, .. } => match &**failure {
                fsl_package_read::BareSelectionFailure::Slot(_) => Code::RuntimeInvariant,
                _ => Code::UnknownRequiredFeature,
            },
            Self::UnknownProtocol { .. }
            | Self::RoleMapping { .. }
            | Self::OverBinding { .. }
            | Self::RolePopulation { .. }
            | Self::Memory(_) => Code::InvalidRuntimeInput,
            Self::Capacity(refusal) => refusal.code(),
            Self::Unsupported(_) | Self::NodeFootprint { .. } | Self::WeakAccessShape(_) => {
                Code::UnsupportedConstruct
            }
            Self::Stopped(stop) => match stop.cause {
                StopCause::Deadline | StopCause::Cancelled => Code::Cancelled,
                StopCause::ValueLimit
                | StopCause::StorageLimit
                | StopCause::SearchLimit
                | StopCause::LiveFrames
                | StopCause::InputLimit => Code::ResourceExhausted,
            },
            Self::Allocation { .. } => Code::ResourceExhausted,
            Self::Fault(_) | Self::CatalogFault(_) => Code::RuntimeInvariant,
        }
    }

    /// The refusal's catalog cause.
    pub fn cause(&self) -> &'static str {
        match self {
            Self::Encoding(EncodingRefusal::Limit(_)) => "input-bytes-exceeded",
            Self::Encoding(EncodingRefusal::Allocation { .. }) => "allocation-failed",
            Self::Encoding(EncodingRefusal::NoEncoding(_)) => "invalid-value",
            Self::PackageParameterType { failure, .. }
            | Self::PackageNodeFootprint { failure, .. } => match &**failure {
                fsl_package_read::BareSelectionFailure::Slot(_) => "established-invariant-broken",
                _ => "unsupported-feature",
            },
            Self::UnknownProtocol { .. }
            | Self::OverBinding { .. }
            | Self::RolePopulation { .. }
            | Self::Memory(_) => "invalid-value",
            Self::RoleMapping { .. } => "wrong-role-mapping",
            Self::Capacity(refusal) => refusal.cause(),
            Self::Unsupported(_) | Self::NodeFootprint { .. } => "not-yet-implemented",
            Self::WeakAccessShape(_) => "weak-access-shape",
            Self::Stopped(stop) => match stop.cause {
                StopCause::Deadline | StopCause::Cancelled => "caller-cancelled",
                StopCause::ValueLimit
                | StopCause::StorageLimit
                | StopCause::SearchLimit
                | StopCause::LiveFrames
                | StopCause::InputLimit => "insufficient-next-charge",
            },
            Self::Allocation { .. } => "allocation-failed",
            Self::Fault(_) => "established-invariant-broken",
            Self::CatalogFault(code) => code.cause(),
        }
    }
}

impl From<Stop> for ProtocolRefusal {
    fn from(stop: Stop) -> Self {
        Self::from_kernel_stop(stop)
    }
}

impl From<std::convert::Infallible> for ProtocolRefusal {
    fn from(never: std::convert::Infallible) -> Self {
        match never {}
    }
}

impl From<StopRecord> for ProtocolRefusal {
    fn from(stop: StopRecord) -> Self {
        Self::Stopped(stop)
    }
}

impl From<ProtocolRefusal> for ExpansionFailure {
    /// A refusal reached while expanding an admitted protocol is either the
    /// same canonical stop, a distinct allocation failure, or an invariant
    /// fault. Ordinary construction refusals cannot occur after admission.
    fn from(refusal: ProtocolRefusal) -> Self {
        match refusal {
            ProtocolRefusal::Stopped(record) => Self::Stopped(record),
            ProtocolRefusal::Allocation { requested_bytes } => Self::Allocation { requested_bytes },
            ProtocolRefusal::Fault(_) => broken(),
            ProtocolRefusal::CatalogFault(code) => Self::Fault(code),
            _ => broken(),
        }
    }
}

impl From<ExpansionFailure> for ProtocolRefusal {
    /// Preserve each non-completion category when an expansion result is
    /// surfaced by protocol construction.
    fn from(failure: ExpansionFailure) -> Self {
        match failure {
            ExpansionFailure::Stopped(record) => Self::Stopped(record),
            ExpansionFailure::Allocation { requested_bytes } => {
                Self::Allocation { requested_bytes }
            }
            failure @ (ExpansionFailure::Fault(_)
            | ExpansionFailure::NativePredicateProvider(_)) => {
                Self::CatalogFault(failure.catalog_code())
            }
        }
    }
}

impl From<ModelKeyExpansionError> for ProtocolRefusal {
    /// A model value construction's stop stays a stop; its encoding refusal
    /// is the refusal itself.
    fn from(error: ModelKeyExpansionError) -> Self {
        match error {
            ModelKeyExpansionError::Expansion(failure) => failure.into(),
            ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop)) => stop.into(),
            ModelKeyExpansionError::Key(ModelKeyError::Encoding(refusal)) => {
                Self::Encoding(refusal)
            }
            ModelKeyExpansionError::Key(_) => Self::fault("a-model-value-construction-completes"),
        }
    }
}

/// A retained slot value as an evaluation frame holds it: a bounded copy
/// under `ctx`.
///
/// # Errors
/// The stop of copying the value under `ctx`.
fn frame_value(
    value: Option<&StorageBox<Value>>,
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, Stop> {
    value
        .map(|value| value.checked_copy(ctx.bounds()))
        .transpose()
}

/// A copy of `value` retained under `ctx`.
///
/// # Errors
/// The stop of copying or retaining the value under `ctx`.
fn retained_copy(value: &Value, ctx: &EvalContext<'_>) -> Result<StorageBox<Value>, Stop> {
    let value = value.checked_copy(ctx.bounds())?;
    StorageBox::admitted(value, ctx.bounds(), ctx.builder())
}

/// A bounded copy of the evaluation frame `frame` under `ctx`.
///
/// # Errors
/// The stop of copying a value under `ctx`.
fn copy_frame(frame: &[Option<Value>], ctx: &EvalContext<'_>) -> Result<Vec<Option<Value>>, Stop> {
    frame
        .iter()
        .map(|value| {
            value
                .as_ref()
                .map(|value| value.checked_copy(ctx.bounds()))
                .transpose()
        })
        .collect()
}

/// The refusal of an `over` binding lookup that failed: a stop stays a stop,
/// any other failure is `refused`.
fn over_binding_failure(
    failure: NotSimulated,
    refused: impl FnOnce() -> ProtocolRefusal,
) -> ProtocolRefusal {
    match failure {
        NotSimulated::Stopped(record) => ProtocolRefusal::Stopped(record),
        NotSimulated::Extent(ClassifyFailure::Stopped(stop)) => {
            ProtocolRefusal::from_kernel_stop(stop)
        }
        _ => refused(),
    }
}

/// A thread's disposition (ADR-027 PS-3).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ProtocolThreadDisposition {
    /// It can still take steps.
    Running,
    /// Its branch body ended.
    Completed,
    /// An `outstanding cancel` join cancelled it.
    Cancelled,
}

impl ProtocolThreadDisposition {
    fn text(self) -> &'static str {
        match self {
            Self::Running => "running",
            Self::Completed => "completed",
            Self::Cancelled => "cancelled",
        }
    }
}

/// One live thread (ADR-027 PS-3): its rest point, its disposition, and
/// for a branch thread the parallel instance and branch label it runs.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Thread {
    rest: Rest,
    disposition: ProtocolThreadDisposition,
    owner: Option<(ParallelKey, String)>,
    pending_access: Option<PendingAccess>,
}

/// The values and memory choices accumulated by the load steps of a
/// multi-location weak-memory access (FR-902).
#[derive(Clone, Debug)]
struct PendingAccess {
    transition: filament_semantic_value::model_transition::ModelTransition,
    receiver: Enc,
    arguments: Vec<Enc>,
    locations: Vec<Location>,
    reads: BTreeMap<Location, PendingRead>,
}

#[derive(Clone, Debug)]
struct PendingRead {
    value: Option<StorageBox<Value>>,
    key: Option<String>,
    choice: memory::ReadChoice,
}

impl PartialEq for PendingRead {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key && self.choice == other.choice
    }
}

impl Eq for PendingRead {}

impl PartialEq for PendingAccess {
    fn eq(&self, other: &Self) -> bool {
        self.transition == other.transition
            && self.receiver == other.receiver
            && self.arguments == other.arguments
            && self.locations == other.locations
            && self.reads == other.reads
    }
}

impl Eq for PendingAccess {}

/// A parallel instance's key (ADR-027 PS-4).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct ParallelKey {
    parent: ThreadPath,
    node: filament_checked::model::protocol::ProtocolNodeId,
    ordinal: u64,
}

/// A parallel instance's record (ADR-027 PS-4).
#[derive(Clone, Debug, Eq, PartialEq)]
struct Parallel {
    settled: bool,
    dispositions: BTreeMap<String, ProtocolThreadDisposition>,
}

/// One bound binder value (ADR-027 PS-5): its value, `None` for an
/// attempt's record (receiver, arguments) when its operation returns no
/// value of the binder's type, which only its effects' enabledness reads
/// (ST-2); and its encoding.
#[derive(Clone, Debug)]
struct Bound {
    value: Option<StorageBox<Value>>,
    enc: Enc,
}

impl Bound {
    /// The binding of `value`, retained under `ctx`, encoded as `enc`.
    ///
    /// # Errors
    /// The stop of admitting the retained value under `ctx`.
    fn retained(value: Value, enc: Enc, ctx: &EvalContext<'_>) -> Result<Self, Stop> {
        let value = StorageBox::admitted(value, ctx.bounds(), ctx.builder())?;
        Ok(Self {
            value: Some(value),
            enc,
        })
    }
}

/// A FIFO key's value: its encoding, ordered by its JCS bytes.
#[derive(Clone, Debug)]
struct FifoKey {
    bytes: Vec<u8>,
    enc: Enc,
}

impl PartialEq for FifoKey {
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes
    }
}

impl Eq for FifoKey {}

impl PartialOrd for FifoKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for FifoKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.bytes.cmp(&other.bytes)
    }
}

/// One queue of a protocol instance (ADR-027 PS-7): its channel, by index,
/// and its FIFO key, `None` for an `unordered` channel.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct QueueKey<K = FifoKey> {
    channel: usize,
    fifo: Option<K>,
}

/// One queue entry (ADR-027 PS-7): the send node and the payload, with the
/// entry's encoding, which names the sending thread too, and its JCS bytes.
#[derive(Clone, Debug)]
struct Entry {
    send: filament_checked::model::protocol::ProtocolNodeId,
    message: MessageOccurrence,
    delivery: u64,
    payload: StorageBox<Value>,
    enc: Enc,
    bytes: Vec<u8>,
    /// The memory view the send carried (SE-1 channel effect); none under a
    /// model whose sends carry none.
    carried: Option<CarriedView>,
}

/// A compensation registration's status (ADR-027 CP-1 to CP-5, FSpec
/// FR-427).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Status {
    /// The forward effect registered the template without activating it.
    Registered,
    /// A trigger activated the registration's compensation lifecycle.
    Activated,
    /// The selected commit closed the registration.
    Closed,
    /// The native Boolean recovery predicate completed with true.
    Recovered,
    /// The native Boolean recovery predicate completed with false.
    Unrecovered,
    /// The native compensation lifecycle expired.
    TimedOut,
}

impl Status {
    fn text(self) -> &'static str {
        match self {
            Self::Registered => "registered",
            Self::Activated => "activated",
            Self::Closed => "closed",
            Self::Recovered => "recovered",
            Self::Unrecovered => "unrecovered",
            Self::TimedOut => "timed-out",
        }
    }

    /// Whether the registration holds its ordinal (CP-1): until it closes
    /// or its compensation thread ends.
    fn live(self) -> bool {
        matches!(self, Self::Registered | Self::Activated)
    }
}

/// A registration's key inside one instance: its template's index, the
/// thread whose effect registered it, and its ordinal.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Registered {
    template: usize,
    thread: ThreadPath,
    ordinal: u64,
}

/// One compensation registration (ADR-027 CP-1): its status and its
/// captures, the registration captures then, once activated, the
/// activation captures.
#[derive(Clone, Debug)]
struct Registration<Capture = Bound, Record = Enc> {
    status: Status,
    captures: Vec<Capture>,
    attempts: Vec<AttemptFact<Record>>,
}

/// One retained compensation attempt (FR-893): its own record and outcome,
/// and the predecessor index when this is a retry.
#[derive(Clone, Debug)]
pub(super) struct AttemptFact<Record = Enc> {
    pub(super) record: Record,
    pub(super) outcome: &'static str,
    pub(super) retry_of: Option<u64>,
}

/// One compensation thread (ADR-027 CP-3): the registration it compensates,
/// its attempt count and its attempt record (PS-8), which it holds only
/// while the key keeps it.
#[derive(Clone, Debug)]
struct Compensating<Capture = Bound> {
    registration: Registered,
    count: u64,
    attempt: Option<Capture>,
}

/// A bounded delivery interval send that filled a blocking queue before all
/// requested entries were appended. The original payload is retained so the
/// sender can continue the same send after a receive frees capacity.
#[derive(Clone, Debug)]
struct PendingSend {
    payload: StorageBox<Value>,
    enc: Enc,
    remaining: u64,
    message: MessageOccurrence,
    next_delivery: u64,
}

/// A role instance's status (ADR-027 RR-3).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RoleStatus {
    Live,
    Retired,
}

impl RoleStatus {
    fn text(self) -> &'static str {
        match self {
            Self::Live => "live",
            Self::Retired => "retired",
        }
    }
}

/// Original instance lifecycle state. Native execution stores its actual
/// references, bound values and encoded attempt facts. Fixed-observation H
/// uses the SAME statuses/keys/maps with original-universe positions and
/// producer roots, so retirement and compensation evidence stay live state.
#[derive(Clone, Debug)]
struct InstanceLifecycle<RoleObject = ObjectReference, Capture = Bound, Record = Enc> {
    roles: BTreeMap<usize, BTreeMap<RoleObject, RoleStatus>>,
    registrations: BTreeMap<Registered, Registration<Capture, Record>>,
    compensating: BTreeMap<ThreadPath, Compensating<Capture>>,
    committed: std::collections::BTreeSet<filament_checked::model::protocol::ProtocolNodeId>,
}

impl<RoleObject, Capture, Record> InstanceLifecycle<RoleObject, Capture, Record> {
    /// Original role-object order and Live test (RR-3).
    fn live_of(&self, index: usize) -> impl Iterator<Item = &RoleObject> {
        self.roles
            .get(&index)
            .into_iter()
            .flatten()
            .filter(|(_, status)| **status == RoleStatus::Live)
            .map(|(object, _)| object)
    }

    /// Original max-live premise; retired entries still prevent respawning.
    fn below_role_max(&self, index: usize, maximum: u64) -> bool {
        u64::try_from(self.live_of(index).count()).is_ok_and(|live| live < maximum)
    }

    /// A scope retirement preserves every known object's retired status.
    fn retire_role(&mut self, index: usize) {
        for status in self.roles.entry(index).or_default().values_mut() {
            *status = RoleStatus::Retired;
        }
    }

    /// CP-4's original commit fold. It precedes activation and registration:
    /// the commit's own record cannot activate a registration it closes.
    #[implements("FR-226-AC-11")]
    fn close_at(
        &mut self,
        node: filament_checked::model::protocol::ProtocolNodeId,
        templates: &[program::Template<'_>],
    ) {
        if !templates
            .iter()
            .any(|template| template.commit == Some(node))
        {
            return;
        }
        self.committed.insert(node);
        for (key, registration) in &mut self.registrations {
            if templates
                .get(key.template)
                .is_some_and(|template| template.commit == Some(node))
                && registration.status == Status::Registered
            {
                registration.status = Status::Closed;
            }
        }
        // PS-8: closing also releases the original held retry record.
        for compensating in self.compensating.values_mut() {
            if templates
                .get(compensating.registration.template)
                .is_some_and(|template| template.commit == Some(node))
            {
                compensating.attempt = None;
            }
        }
    }

    /// The original CP-1 least-free ordinal query. The caller admits each
    /// actual key copy/comparison before it happens; ordinary execution has
    /// the same query with an infallible callback and no additional counter.
    #[implements("FR-226-AC-11")]
    fn free_registration_ordinal_with<E>(
        &self,
        template: usize,
        thread: &ThreadPath,
        mut before_lookup: impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Option<u64>, E> {
        for candidate in 0u64.. {
            before_lookup(candidate)?;
            if self
                .registrations
                .get(&Registered {
                    template,
                    thread: thread.clone(),
                    ordinal: candidate,
                })
                .is_none_or(|registration| !registration.status.live())
            {
                return Ok(Some(candidate));
            }
        }
        Ok(None)
    }

    #[implements("FR-226-AC-11")]
    fn template_closed(&self, template: &program::Template<'_>) -> bool {
        template
            .commit
            .is_some_and(|node| self.committed.contains(&node))
    }

    /// Original ST-11/16/17 bookkeeping shared by every actual dispatched
    /// attempt outcome. The held record is constructed only while a later
    /// retry can read it (PS-8); the immutable attempt fact always remains.
    #[implements("FR-226-AC-11")]
    fn record_compensation_attempt(
        &mut self,
        path: &ThreadPath,
        template: &program::Template<'_>,
        capture: impl FnOnce() -> Capture,
        record: impl FnOnce() -> Record,
        outcome: &'static str,
    ) {
        if let Some(thread) = self.compensating.get_mut(path) {
            let retry_of = (thread.count > 0).then_some(thread.count);
            thread.count = thread.count.saturating_add(1);
            thread.attempt =
                (template.keeps_attempt && thread.count < template.attempts).then(capture);
            if let Some(registration) = self.registrations.get_mut(&thread.registration) {
                registration.attempts.push(AttemptFact {
                    record: record(),
                    outcome,
                    retry_of,
                });
            }
        }
    }

    /// Removing the original compensation owner also releases its held retry
    /// record. The caller separately removes that native runtime thread.
    #[implements("FR-226-AC-11")]
    fn end_compensation(&mut self, path: &ThreadPath, status: Status) -> Option<Registered> {
        let compensating = self.compensating.remove(path)?;
        if let Some(registration) = self.registrations.get_mut(&compensating.registration) {
            registration.status = status;
        }
        Some(compensating.registration)
    }

    /// Every still-owned original capture, including retained retry records.
    fn captures(&self) -> impl Iterator<Item = &Capture> {
        self.registrations
            .values()
            .flat_map(|registration| registration.captures.iter())
            .chain(
                self.compensating
                    .values()
                    .filter_map(|thread| thread.attempt.as_ref()),
            )
    }

    /// Every retained original attempt record, including predecessor facts.
    fn records(&self) -> impl Iterator<Item = &Record> {
        self.registrations
            .values()
            .flat_map(|registration| registration.attempts.iter().map(|attempt| &attempt.record))
    }
}

impl<RoleObject, Capture, Record> Default for InstanceLifecycle<RoleObject, Capture, Record> {
    fn default() -> Self {
        Self {
            roles: BTreeMap::new(),
            registrations: BTreeMap::new(),
            compensating: BTreeMap::new(),
            committed: std::collections::BTreeSet::new(),
        }
    }
}

/// One live protocol instance (ADR-027 AE-2).
#[derive(Clone, Debug)]
struct Instance {
    /// The value bound to the protocol's `over` input for this instance.
    over: StorageBox<Value>,
    /// The trigger record that started the instance under `activation on
    /// each`, which the activation binder reads (ADR-027 AE-1).
    trigger: Option<Bound>,
    /// The protocol's captures in source order, evaluated once when the
    /// instance starts and frozen (ADR-027 ST-13).
    captures: Vec<Bound>,
    /// Actual role and compensation lifecycle, retained by the same owner.
    lifecycle: InstanceLifecycle,
    threads: BTreeMap<ThreadPath, Thread>,
    parallels: BTreeMap<ParallelKey, Parallel>,
    /// Every live thread's binder environment (ADR-027 PS-5), by the thread
    /// that holds it, then binder node: each thread reads its own entry, and
    /// holds its own copy of every value it reads.
    environments:
        BTreeMap<ThreadPath, BTreeMap<filament_checked::model::protocol::ProtocolNodeId, Bound>>,
    /// Each `repeat` counter, by (repeat node, thread) (ADR-027 PS-6).
    counters: BTreeMap<
        (
            filament_checked::model::protocol::ProtocolNodeId,
            ThreadPath,
        ),
        u64,
    >,
    /// The first-decision variant for each active proof-loop invocation,
    /// separate from the bounded-repeat counters above.
    loop_variants: BTreeMap<
        (
            filament_checked::model::protocol::ProtocolNodeId,
            ThreadPath,
        ),
        StorageBox<Value>,
    >,
    /// First loop-proof failure in this instance, for the proof item to
    /// consume at the corresponding reachable state.
    loop_proof_violation: Option<ProtocolLoopProofViolation>,
    /// The next occurrence ordinal of each send node on each thread path.
    message_ordinals: BTreeMap<
        (
            filament_checked::model::protocol::ProtocolNodeId,
            ThreadPath,
        ),
        u64,
    >,
    /// The next occurrence ordinal of each effect node on each thread path.
    effect_ordinals: BTreeMap<
        (
            filament_checked::model::protocol::ProtocolNodeId,
            ThreadPath,
        ),
        u64,
    >,
    /// The next delivery index of each message, retained after a copy leaves
    /// the queue so a later duplicate never reuses an index.
    next_deliveries: BTreeMap<MessageOccurrence, u64>,
    /// Each non-empty queue, a `fifo` one in delivery order and an
    /// `unordered` one in ascending JCS bytes of its entries (PS-7).
    queues: BTreeMap<QueueKey, Vec<Entry>>,
    /// The unfinished count of each interval delivery send, keyed by its
    /// sending thread and static send node.
    pending_sends: BTreeMap<
        (
            ThreadPath,
            filament_checked::model::protocol::ProtocolNodeId,
        ),
        PendingSend,
    >,
}

impl Instance {
    /// A new instance over `over`, started by `trigger`, with no thread.
    fn new(over: StorageBox<Value>, trigger: Option<Bound>) -> Self {
        Self {
            over,
            trigger,
            captures: Vec::new(),
            lifecycle: InstanceLifecycle::default(),
            threads: BTreeMap::new(),
            parallels: BTreeMap::new(),
            environments: BTreeMap::new(),
            counters: BTreeMap::new(),
            loop_variants: BTreeMap::new(),
            loop_proof_violation: None,
            message_ordinals: BTreeMap::new(),
            effect_ordinals: BTreeMap::new(),
            next_deliveries: BTreeMap::new(),
            queues: BTreeMap::new(),
            pending_sends: BTreeMap::new(),
        }
    }
}

fn tree_map_retained_bytes<K, V>(len: usize) -> usize {
    len.saturating_mul(
        std::mem::size_of::<(K, V)>().saturating_add(3 * std::mem::size_of::<usize>()),
    )
}

fn tree_set_retained_bytes<T>(len: usize) -> usize {
    len.saturating_mul(std::mem::size_of::<T>().saturating_add(3 * std::mem::size_of::<usize>()))
}

fn thread_path_retained_bytes(path: &ThreadPath) -> usize {
    path.steps.iter().fold(
        std::mem::size_of::<ThreadPath>().saturating_add(path.steps.capacity().saturating_mul(
            std::mem::size_of::<crate::simulation::protocol::identity::PathStep>(),
        )),
        |bytes, step| {
            let capacity = match step {
                crate::simulation::protocol::identity::PathStep::Branch {
                    node, branch, ..
                } => node.capacity().saturating_add(branch.capacity()),
                crate::simulation::protocol::identity::PathStep::Compensation {
                    template, ..
                } => template.capacity(),
            };
            bytes.saturating_add(capacity)
        },
    )
}

fn message_occurrence_retained_bytes(message: &MessageOccurrence) -> usize {
    std::mem::size_of::<MessageOccurrence>()
        .saturating_add(message.node().len())
        .saturating_add(thread_path_retained_bytes(message.path()))
}

/// The bytes `value` retains, measured under `bounds`.
fn value_retained_bytes(
    value: Option<&Value>,
    bounds: &filament_exact::Bounds,
) -> Result<usize, Stop> {
    value.map_or(Ok(0), |value| value.checked_retained_bytes(bounds))
}

fn bound_retained_bytes(bound: &Bound, bounds: &filament_exact::Bounds) -> Result<usize, Stop> {
    Ok(std::mem::size_of::<Bound>()
        .saturating_add(value_retained_bytes(bound.value.as_deref(), bounds)?))
}

impl Thread {
    fn retained_bytes(&self, bounds: &filament_exact::Bounds) -> Result<usize, Stop> {
        let mut read_bytes = 0usize;
        if let Some(pending) = &self.pending_access {
            for read in pending.reads.values() {
                read_bytes = read_bytes
                    .saturating_add(value_retained_bytes(read.value.as_deref(), bounds)?)
                    .saturating_add(read.key.as_ref().map_or(0, String::capacity));
            }
        }
        Ok(std::mem::size_of::<Self>()
            .saturating_add(
                self.owner
                    .as_ref()
                    .map_or(0, |(_, branch)| branch.capacity()),
            )
            .saturating_add(self.pending_access.as_ref().map_or(0, |pending| {
                std::mem::size_of::<PendingAccess>()
                    .saturating_add(pending.transition.retained_bytes())
                    .saturating_add(
                        pending
                            .arguments
                            .capacity()
                            .saturating_mul(std::mem::size_of::<Enc>()),
                    )
                    .saturating_add(
                        pending
                            .locations
                            .capacity()
                            .saturating_mul(std::mem::size_of::<Location>()),
                    )
                    .saturating_add(tree_map_retained_bytes::<Location, PendingRead>(
                        pending.reads.len(),
                    ))
            }))
            .saturating_add(read_bytes))
    }
}

impl Instance {
    #[implements("FR-255-AC-42")]
    fn retained_bytes(
        &self,
        bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
    ) -> Result<usize, Stop> {
        let trigger = match &self.trigger {
            Some(trigger) => bound_retained_bytes(trigger, bounds)?,
            None => 0,
        };
        let mut bytes = std::mem::size_of::<Self>()
            .saturating_add(self.over.checked_retained_bytes(bounds)?)
            .saturating_add(trigger)
            .saturating_add(
                self.captures
                    .capacity()
                    .saturating_mul(std::mem::size_of::<Bound>()),
            );
        for bound in &self.captures {
            bytes = bytes.saturating_add(bound_retained_bytes(bound, bounds)?);
        }

        bytes = bytes
            .saturating_add(tree_map_retained_bytes::<
                usize,
                BTreeMap<ObjectReference, RoleStatus>,
            >(self.lifecycle.roles.len()))
            .saturating_add(tree_map_retained_bytes::<ThreadPath, Thread>(
                self.threads.len(),
            ))
            .saturating_add(tree_map_retained_bytes::<ParallelKey, Parallel>(
                self.parallels.len(),
            ))
            .saturating_add(tree_map_retained_bytes::<
                ThreadPath,
                BTreeMap<filament_checked::model::protocol::ProtocolNodeId, Bound>,
            >(self.environments.len()))
            .saturating_add(tree_map_retained_bytes::<
                (
                    filament_checked::model::protocol::ProtocolNodeId,
                    ThreadPath,
                ),
                u64,
            >(self.counters.len()))
            .saturating_add(tree_map_retained_bytes::<
                (
                    filament_checked::model::protocol::ProtocolNodeId,
                    ThreadPath,
                ),
                Value,
            >(self.loop_variants.len()))
            .saturating_add(tree_map_retained_bytes::<
                (
                    filament_checked::model::protocol::ProtocolNodeId,
                    ThreadPath,
                ),
                u64,
            >(self.message_ordinals.len()))
            .saturating_add(tree_map_retained_bytes::<
                (
                    filament_checked::model::protocol::ProtocolNodeId,
                    ThreadPath,
                ),
                u64,
            >(self.effect_ordinals.len()))
            .saturating_add(tree_map_retained_bytes::<MessageOccurrence, u64>(
                self.next_deliveries.len(),
            ))
            .saturating_add(tree_map_retained_bytes::<QueueKey, Vec<Entry>>(
                self.queues.len(),
            ))
            .saturating_add(tree_map_retained_bytes::<
                (
                    ThreadPath,
                    filament_checked::model::protocol::ProtocolNodeId,
                ),
                PendingSend,
            >(self.pending_sends.len()))
            .saturating_add(tree_map_retained_bytes::<Registered, Registration>(
                self.lifecycle.registrations.len(),
            ))
            .saturating_add(tree_map_retained_bytes::<ThreadPath, Compensating>(
                self.lifecycle.compensating.len(),
            ))
            .saturating_add(tree_set_retained_bytes::<
                filament_checked::model::protocol::ProtocolNodeId,
            >(self.lifecycle.committed.len()))
            .saturating_add(std::mem::size_of_val(&self.loop_proof_violation));

        for objects in self.lifecycle.roles.values() {
            bytes = bytes.saturating_add(tree_map_retained_bytes::<ObjectReference, RoleStatus>(
                objects.len(),
            ));
        }
        for (path, thread) in &self.threads {
            bytes = bytes
                .saturating_add(thread_path_retained_bytes(path))
                .saturating_add(thread.retained_bytes(bounds)?);
        }
        for (key, parallel) in &self.parallels {
            bytes = bytes
                .saturating_add(thread_path_retained_bytes(&key.parent))
                .saturating_add(
                    tree_map_retained_bytes::<String, ProtocolThreadDisposition>(
                        parallel.dispositions.len(),
                    ),
                );
            bytes =
                bytes.saturating_add(parallel.dispositions.keys().fold(0usize, |bytes, branch| {
                    bytes.saturating_add(branch.capacity())
                }));
        }
        for (path, environment) in &self.environments {
            bytes = bytes
                .saturating_add(thread_path_retained_bytes(path))
                .saturating_add(tree_map_retained_bytes::<
                    filament_checked::model::protocol::ProtocolNodeId,
                    Bound,
                >(environment.len()));
            for bound in environment.values() {
                bytes = bytes.saturating_add(bound_retained_bytes(bound, bounds)?);
            }
        }
        for ((_, path), value) in &self.loop_variants {
            bytes = bytes
                .saturating_add(thread_path_retained_bytes(path))
                .saturating_add(value.checked_retained_bytes(bounds)?);
        }
        for ((_, path), _) in self
            .counters
            .iter()
            .chain(self.message_ordinals.iter())
            .chain(self.effect_ordinals.iter())
        {
            bytes = bytes.saturating_add(thread_path_retained_bytes(path));
        }
        for message in self.next_deliveries.keys() {
            bytes = bytes.saturating_add(message_occurrence_retained_bytes(message));
        }
        for (queue, entries) in &self.queues {
            bytes = bytes.saturating_add(
                entries
                    .capacity()
                    .saturating_mul(std::mem::size_of::<Entry>()),
            );
            if let Some(key) = &queue.fifo {
                bytes = bytes.saturating_add(key.bytes.capacity());
            }
            for entry in entries {
                bytes = bytes
                    .saturating_add(entry.payload.checked_retained_bytes(bounds)?)
                    .saturating_add(entry.bytes.capacity())
                    .saturating_add(message_occurrence_retained_bytes(&entry.message));
            }
        }
        for ((path, _), send) in &self.pending_sends {
            bytes = bytes
                .saturating_add(thread_path_retained_bytes(path))
                .saturating_add(send.payload.checked_retained_bytes(bounds)?)
                .saturating_add(message_occurrence_retained_bytes(&send.message));
        }
        for (registered, registration) in &self.lifecycle.registrations {
            bytes = bytes
                .saturating_add(thread_path_retained_bytes(&registered.thread))
                .saturating_add(
                    registration
                        .captures
                        .capacity()
                        .saturating_mul(std::mem::size_of::<Bound>()),
                )
                .saturating_add(
                    registration
                        .attempts
                        .capacity()
                        .saturating_mul(std::mem::size_of::<AttemptFact>()),
                );
        }
        for (path, compensating) in &self.lifecycle.compensating {
            bytes = bytes
                .saturating_add(thread_path_retained_bytes(path))
                .saturating_add(thread_path_retained_bytes(
                    &compensating.registration.thread,
                ));
        }
        for capture in self.lifecycle.captures() {
            bytes = bytes.saturating_add(bound_retained_bytes(capture, bounds)?);
        }
        Ok(bytes)
    }

    /// FR-736's instance recovery summary over this instance's registrations.
    pub(super) fn recovery_summary(&self) -> &'static str {
        let mut successful = false;
        let mut unsuccessful = false;
        let mut pending = false;
        for registration in self.lifecycle.registrations.values() {
            match registration.status {
                Status::Activated => pending = true,
                Status::Recovered => successful = true,
                Status::Unrecovered | Status::TimedOut => unsuccessful = true,
                Status::Registered | Status::Closed => {}
            }
        }
        if pending {
            "pending"
        } else if successful && unsuccessful {
            "partially-recovered"
        } else if successful {
            "recovered"
        } else if unsuccessful {
            "unrecovered"
        } else {
            "untriggered"
        }
    }

    /// The live instances of the replicated role `index` (ADR-027 RR-3), in
    /// object order.
    fn live_of(&self, index: usize) -> impl Iterator<Item = &ObjectReference> {
        self.lifecycle.live_of(index)
    }

    /// The value the thread `reader` reads for the binder of `node`: its own
    /// environment's entry (ADR-027 PS-5).
    fn entry(
        &self,
        node: filament_checked::model::protocol::ProtocolNodeId,
        reader: &ThreadPath,
    ) -> Option<&Bound> {
        self.environments.get(reader)?.get(&node)
    }

    /// The entries of the thread `holder`'s environment.
    fn environment<'i>(
        &'i self,
        holder: &ThreadPath,
    ) -> impl Iterator<Item = (filament_checked::model::protocol::ProtocolNodeId, &'i Bound)> + 'i
    {
        self.environments
            .get(holder)
            .into_iter()
            .flat_map(|environment| environment.iter().map(|(node, bound)| (*node, bound)))
    }
}

/// A protocol state (ADR-027 PS-8).
pub struct ProtocolState<M: MemoryModel> {
    model: ModelSimState,
    instances: BTreeMap<u64, Instance>,
    memory: M::Component,
    /// The value used for this root state, including before an `on each`
    /// instance is activated.
    over: StorageBox<Value>,
    /// Findings raised while creating the initial protocol instance. An
    /// undefined expression at that position is settled by the ordinary
    /// finding path, with the empty prefix.
    initial_findings: Vec<ModelFinding>,
    /// Original step observation shared with the transition that reached this row.
    c4_visit: Option<Arc<fsl_semantics::model::object_environment::StepPosition>>,
}

/// Compact reconstruction data for a retained protocol state. The model
/// payload is represented by its canonical key; protocol control metadata is
/// copied so restoration never expands the state graph.
#[derive(Clone, Debug)]
pub struct ProtocolStateReconstruction<C> {
    model_key: Vec<u8>,
    instances: BTreeMap<u64, Instance>,
    memory: C,
    over: StorageBox<Value>,
    initial_findings: Vec<ModelFinding>,
}

impl<M: MemoryModel> Clone for ProtocolState<M> {
    fn clone(&self) -> Self {
        Self {
            model: self.model.clone(),
            instances: self.instances.clone(),
            memory: self.memory.clone(),
            over: self.over.clone(),
            initial_findings: self.initial_findings.clone(),
            c4_visit: self.c4_visit.clone(),
        }
    }
}

impl<M: MemoryModel> std::fmt::Debug for ProtocolState<M> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ProtocolState")
            .field("model", &self.model)
            .field("instances", &self.instances)
            .field("memory", &self.memory)
            .field("over", &self.over)
            .field("initial_findings", &self.initial_findings)
            .finish()
    }
}

impl<M: MemoryModel> ProtocolState<M> {
    /// The model state.
    pub fn model(&self) -> &ModelSimState {
        &self.model
    }

    /// The value this protocol instance was created for, including a finite
    /// scalar `over` input.
    pub fn over(&self) -> &Value {
        &self.over
    }

    /// The memory component.
    pub fn memory(&self) -> &M::Component {
        &self.memory
    }

    /// Conservative storage for the protocol state, its memory component,
    /// and its owned instance records. Dynamic payloads represented by the
    /// canonical state key are charged separately by the liveness cache.
    ///
    /// # Errors
    ///
    /// The stop of measuring a retained value under `bounds` and `storage`.
    #[implements("FR-255-AC-42")]
    pub fn retained_bytes(
        &self,
        memory_model: &M,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<usize, Stop> {
        let mut bytes = std::mem::size_of::<Self>()
            .saturating_add(memory_model.retained_component_bytes(&self.memory, bounds, storage)?)
            .saturating_add(tree_map_retained_bytes::<u64, Instance>(
                self.instances.len(),
            ));
        for instance in self.instances.values() {
            bytes = bytes.saturating_add(instance.retained_bytes(bounds, storage)?);
        }
        Ok(bytes)
    }

    /// Whether some protocol instance is live (ADR-027 PD-1).
    pub fn has_live_instance(&self) -> bool {
        !self.instances.is_empty()
    }
}

/// One live thread as a reader sees it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ThreadView {
    /// Its path.
    pub path: ThreadPath,
    /// Its rest point.
    pub rest_point: RestPoint,
    /// Its disposition.
    pub disposition: ProtocolThreadDisposition,
}

/// FSpec FR-425's state key: FR-181's `simulation-state` envelope with the
/// protocol members and the memory model's component (ADR-027 PS-8).
pub struct ProtocolKey<C> {
    members: Vec<(&'static str, Enc)>,
    memory: C,
}

impl<C: Encode> Encode for ProtocolKey<C> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        Envelope {
            members: &self.members,
            memory: &self.memory,
        }
        .encode_into(writer)
    }
}

/// A [`ProtocolKey`]'s layout, over borrowed parts: the one place both its
/// [`Encode`] implementation and its directly written bytes
/// ([`Envelope::to_vec`]) take the members from.
struct Envelope<'k, C> {
    members: &'k [(&'static str, Enc)],
    memory: &'k C,
}

impl<C> Envelope<'_, C> {
    /// The name of the memory model's member.
    const MEMORY: &'static str = "memory";
}

impl<C: Encode> Encode for Envelope<'_, C> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_object()?;
        for (name, value) in self.members {
            writer.name(name)?;
            value.encode_into(writer)?;
        }
        writer.name(Self::MEMORY)?;
        self.memory.encode_into(writer)?;
        writer.end_object()
    }
}

impl<C: Encode> Envelope<'_, C> {
    /// The key's RFC 8785 bytes under `limits`, the memory member's bytes
    /// `memory` when the memory model wrote them: the members written by
    /// `canonical` beside those bytes, or else this envelope's [`Encode`]
    /// bytes and refusal.
    fn to_vec(
        &self,
        canonical: &Canonicalizer,
        memory: Option<&[u8]>,
        limits: filament_canonical::Limits,
    ) -> Result<Vec<u8>, Error> {
        match memory
            .and_then(|memory| canonical.object_with(self.members, Self::MEMORY, memory, limits))
        {
            Some(bytes) => Ok(bytes),
            None => filament_canonical::to_vec(self, limits),
        }
    }
}

/// FR-215 "Model checking a protocol subject" (ADR-027 TS-5): the roots of
/// `protocol` beside its model's: the record type of every binder of an
/// `event`, `send`, `receive` and `finish` step, each at the admitted
/// parameter node `graph` keys it by, and the attempt type of every
/// compensation template, at its admitted compensation node. A binder's
/// bounded record type this module cannot enumerate is refused when the
/// system is built ([`Unsupported::UnenumerableRecord`]); an attempt type it
/// cannot enumerate is an unbounded root. Each type is a bounded copy under
/// `bounds` and `storage`.
///
/// # Errors
///
/// The stop of copying a root type.
pub fn protocol_domains(
    protocol: &CheckedProtocol,
    evaluator: &dyn ModelEvaluator,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<(NodeKey, ValueType)>, Stop> {
    let Some(keys) = evaluator.protocol_node_keys(protocol.name()) else {
        return Ok(Vec::new());
    };
    let mut domains = Vec::new();
    for binder in protocol.slots().scopes().binders() {
        if !binder.ranged() {
            continue;
        }
        // The admitted parameter node of the binder the introducing node
        // declares under this name.
        let Some(introducing) = binder.node() else {
            continue;
        };
        let Some(key) = keys
            .binders()
            .iter()
            .find(|key| key.introducing() == Some(introducing) && key.name() == binder.name())
        else {
            continue;
        };
        let value_type = binder.value_type().checked_copy(bounds, storage)?;
        domains.push((
            key.node().clone(),
            super::model::root_classification_type(value_type),
        ));
    }
    // A `cattempt` takes one record of its template's attempt type (ST-11).
    for (index, template) in protocol.obligations().compensations().iter().enumerate() {
        let Some(node) = keys.compensations().get(&index) else {
            continue;
        };
        let attempt = template.attempt_type().checked_copy(bounds, storage)?;
        domains.push((
            node.clone(),
            super::model::root_classification_type(attempt),
        ));
    }
    Ok(domains)
}

/// ADR-027 TS-5, ST-11: a bounded attempt type that `values_of` cannot
/// enumerate (a `String` or `Text` field, say, which `classify_extent` takes
/// as bounded) is as unbounded to the run as an `Integer`: every leaf that
/// cannot be enumerated is a domain of the request, at its child-index path.
#[implements("FR-1048-AC-3")]
fn check_attempt_types(
    model: &ModelSystem<'_>,
    protocol: &CheckedProtocol,
    evaluator: &dyn ModelEvaluator,
    ctx: &EvalContext<'_>,
) -> Result<(), NotSimulated> {
    let keys = evaluator.protocol_node_keys(protocol.name());
    check_attempt_domains(
        model,
        ctx,
        protocol
            .obligations()
            .compensations()
            .iter()
            .enumerate()
            .filter_map(|(index, template)| {
                keys.and_then(|keys| keys.compensations().get(&index))
                    .map(|key| (key, template.attempt_type()))
            }),
    )
}

#[implements("FR-1048-AC-3")]
fn check_attempt_domains<'a>(
    model: &ModelSystem<'_>,
    ctx: &EvalContext<'_>,
    attempts: impl IntoIterator<Item = (&'a NodeKey, &'a ValueType)>,
) -> Result<(), NotSimulated> {
    let mut domains = BTreeMap::new();
    for (node, value_type) in attempts {
        if model
            .enumerates(value_type, ctx)
            .map_err(NotSimulated::native_construction)?
        {
            continue;
        }
        for path in model
            .unenumerable_paths(value_type, ctx)
            .map_err(NotSimulated::native_construction)?
        {
            domains.insert(
                DomainKey::Node {
                    node: node.clone(),
                    path,
                },
                DomainKind::Integer,
            );
        }
    }
    match ClaimExtent::from_domains(domains) {
        ClaimExtent::Bounded => Ok(()),
        ClaimExtent::Unbounded(domains) => Err(NotSimulated::RequiresBound(RequiresBound {
            domains: Some(domains),
            capacities: Vec::new(),
            clock_references: Vec::new(),
        })),
    }
}

/// FR-215 (ADR-027 TS-5): FR-101's requires-bound pre-check over the roots
/// of `model` and of `protocol`, with no state explored. A capacity name
/// `capacities` leaves unbound is an unbounded root too (FSpec FR-785): it
/// is reported with the other unbounded roots in one requires-bound.
///
/// # Errors
///
/// [`NotSimulated::RequiresBound`] when a root is unbounded, naming every
/// unbound capacity name with it;
/// [`NotSimulated::UnboundCapacity`] when only capacity names are;
/// [`NotSimulated::Extent`] when classification stops.
pub fn check_protocol_bounds(
    model: &ModelSystem<'_>,
    protocol: &CheckedProtocol,
    capacities: &Capacities,
    evaluator: &dyn ModelEvaluator,
    position_limit: u64,
    ctx: &EvalContext<'_>,
) -> Result<(), NotSimulated> {
    let domains = subject_domains(model, protocol, evaluator, ctx)?;
    check_protocol_root_bounds(model, &domains, capacities, position_limit, ctx)?;
    check_attempt_types(model, protocol, evaluator, ctx)
        .map_err(|refusal| with_unbound_capacities(refusal, capacities))?;
    check_capacity_bounds(capacities)
}

/// Classify the native package protocol's ranged binders and model roots,
/// retaining every unbound symbolic capacity in the same requires-bound.
///
/// # Errors
/// Returns the same typed root and capacity refusals as [`check_protocol_bounds`].
#[implements("FR-1048-AC-2", "FR-1048-AC-3", "FR-1048-AC-6")]
#[implements("FR-226-AC-7", "FR-226-AC-9", "FR-940-AC-6")]
pub fn check_package_protocol_bounds(
    model: &ModelSystem<'_>,
    program: &PackageProtocolProgram<'_>,
    capacities: &Capacities,
    position_limit: u64,
    ctx: &EvalContext<'_>,
) -> Result<(), NotSimulated> {
    use fsl_package_read::protocol_view::ControlOperation;
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let mut domains = model.rooted_domains(ctx)?;
    for control in program.controls.values().filter(|control| {
        matches!(
            control.operation,
            ControlOperation::Event
                | ControlOperation::Effect
                | ControlOperation::Commit
                | ControlOperation::Send
                | ControlOperation::Receive
        )
    }) {
        if let Some((key, value_type)) = control
            .binder_key
            .as_ref()
            .zip(control.binder_type.as_ref())
        {
            let value_type = value_type.checked_copy(bounds, storage)?;
            domains.push((
                key.clone(),
                Vec::new(),
                super::model::root_classification_type(value_type),
            ));
        }
    }
    if let Some(activation) = &program.activation {
        let value_type = activation.value_type.checked_copy(bounds, storage)?;
        domains.push((
            activation.key.clone(),
            Vec::new(),
            super::model::root_classification_type(value_type),
        ));
    }
    let finish = program.finish_binder_type.checked_copy(bounds, storage)?;
    domains.push((
        program.finish_binder_key.clone(),
        Vec::new(),
        super::model::root_classification_type(finish),
    ));
    for template in &program.templates {
        if let Some(key) = &template.identity {
            let attempt = template.attempt_type.checked_copy(bounds, storage)?;
            domains.push((
                key.clone(),
                Vec::new(),
                super::model::root_classification_type(attempt),
            ));
        }
    }
    check_protocol_root_bounds(model, &domains, capacities, position_limit, ctx)?;
    check_attempt_domains(
        model,
        ctx,
        program.templates.iter().filter_map(|template| {
            template
                .identity
                .as_ref()
                .map(|key| (key, &*template.attempt_type))
        }),
    )
    .map_err(|refusal| with_unbound_capacities(refusal, capacities))?;
    check_capacity_bounds(capacities)
}

fn with_unbound_capacities(refusal: NotSimulated, capacities: &Capacities) -> NotSimulated {
    match refusal {
        NotSimulated::RequiresBound(mut bound) => {
            bound.capacities = capacities.unbound().to_vec();
            NotSimulated::RequiresBound(bound)
        }
        other => other,
    }
}

fn check_protocol_root_bounds(
    model: &ModelSystem<'_>,
    domains: &[(NodeKey, Vec<u32>, ValueType)],
    capacities: &Capacities,
    position_limit: u64,
    ctx: &EvalContext<'_>,
) -> Result<(), NotSimulated> {
    let ordinary = match check_requires_bound(
        &roots(domains),
        model.types(),
        position_limit,
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(()) => None,
        Err(NotSimulated::RequiresBound(bound)) => bound.domains,
        Err(other) => return Err(other),
    };
    // Retain the complete generic list before collecting the clock sites.
    // Extent/resource failures above remain immediate; this pass neither
    // reclassifies the generic roots nor spends another position ceiling.
    let clock_references = super::model::clock_reference_domains(model, domains, None, ctx)?;
    if ordinary.is_some() || !clock_references.is_empty() {
        return Err(with_unbound_capacities(
            NotSimulated::RequiresBound(RequiresBound {
                domains: ordinary,
                capacities: Vec::new(),
                clock_references,
            }),
            capacities,
        ));
    }
    Ok(())
}

fn check_capacity_bounds(capacities: &Capacities) -> Result<(), NotSimulated> {
    if capacities.unbound().is_empty() {
        Ok(())
    } else {
        Err(NotSimulated::UnboundCapacity(capacities.unbound().to_vec()))
    }
}

/// The roots of `model` and of `protocol`.
fn subject_domains(
    model: &ModelSystem<'_>,
    protocol: &CheckedProtocol,
    evaluator: &dyn ModelEvaluator,
    ctx: &EvalContext<'_>,
) -> Result<Vec<(NodeKey, Vec<u32>, ValueType)>, NotSimulated> {
    let mut domains = model.rooted_domains(ctx)?;
    domains.extend(
        protocol_domains(protocol, evaluator, ctx.bounds(), ctx.builder())?
            .into_iter()
            .map(|(node, value_type)| (node, Vec::new(), value_type)),
    );
    Ok(domains)
}

/// `domains` as the requires-bound pre-check reads them.
fn roots(domains: &[(NodeKey, Vec<u32>, ValueType)]) -> Vec<(NodeKey, Vec<u32>, &ValueType)> {
    domains
        .iter()
        .map(|(id, base, value_type)| (id.clone(), base.clone(), value_type))
        .collect()
}

/// FR-101's `explore_request` over `system`, the roots of its model and of
/// its protocol (ADR-027 TS-5) and the package's `TypeEnvironment`.
///
/// # Errors
///
/// [`NotSimulated`] as `explore_request` returns it, before any state is
/// expanded when a root is unbounded.
pub fn explore_protocol<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    position_limit: u64,
    limits: crate::simulation::explore::ExplorationLimits,
    poll: impl FnMut() -> bool,
    ctx: &mut EvalContext<'_>,
) -> Result<crate::simulation::explore::Exploration<ModelFinding>, NotSimulated> {
    if let Some(protocol) = system.protocol {
        check_attempt_types(&system.model, protocol, system.evaluator, ctx)?;
    }
    let domains = match system.protocol {
        None => system.model.rooted_domains(ctx)?,
        Some(protocol) => subject_domains(&system.model, protocol, system.evaluator, ctx)?,
    };
    crate::simulation::explore::explore_request(
        system,
        &roots(&domains),
        system.model.types(),
        position_limit,
        limits,
        identity_limits(),
        None,
        poll,
        ctx,
    )
}

/// The `over` parameter's value: the reference to `over`'s key in its
/// declared type's universe.
#[implements("FR-125-AC-9", "FR-205-AC-18")]
pub(crate) fn over_value(
    model: &ModelSystem<'_>,
    protocol: &CheckedProtocol,
    over: &ModelInstance,
    ctx: &EvalContext<'_>,
) -> Result<Value, ProtocolRefusal> {
    let input = protocol
        .slots()
        .scopes()
        .binders()
        .first()
        .filter(|binder| binder.node().is_none())
        .ok_or_else(|| ProtocolRefusal::fault("a-protocol-has-an-over-input"))?;
    let refused = || ProtocolRefusal::OverBinding {
        parameter: input.name().to_owned(),
        object: over.key.clone(),
    };
    let ValueType::Reference(object_type) = &input.value_type() else {
        return Err(ProtocolRefusal::fault("over-value-request-is-reference"));
    };
    let instances = model
        .hyper_bindable(object_type, ctx.bounds(), ctx.builder())
        .map_err(|failure| over_binding_failure(failure, refused))?;
    if !instances.contains(over) {
        return Err(refused());
    }
    model
        .written_reference(object_type.clone(), over, ctx.bounds(), ctx.builder())?
        .map(Value::Reference)
        .map_err(|_| refused())
}

/// The finite values of a protocol's `over` binder. FR-882-AC-3 binds an
/// object input as the subject's selected object and enumerates every value
/// of any other finite type.
fn over_values(
    model: &ModelSystem<'_>,
    protocol: &CheckedProtocol,
    over: &ModelInstance,
    ctx: &EvalContext<'_>,
) -> Result<BoundedDomain, ProtocolRefusal> {
    let input = protocol
        .slots()
        .scopes()
        .binders()
        .first()
        .filter(|binder| binder.node().is_none())
        .ok_or_else(|| ProtocolRefusal::fault("a-protocol-has-an-over-input"))?;
    if matches!(input.value_type(), ValueType::Reference(_)) {
        return over_value(model, protocol, over, ctx).map(BoundedDomain::single);
    }
    if !model
        .enumerates(input.value_type(), ctx)
        .map_err(ProtocolRefusal::from)?
    {
        return Err(ProtocolRefusal::Unsupported(
            Unsupported::UnenumerableRecord,
        ));
    }
    model
        .bounded_domain(input.value_type(), &[], ctx)
        .map_err(ProtocolRefusal::from)
}

/// Use the same admitted subject binding for candidate selection and execution.
#[implements("FR-125-AC-9", "FR-882-AC-3")]
fn package_over_values(
    model: &ModelSystem<'_>,
    package: &PackageProtocolProgram<'_>,
    over: &ModelInstance,
    ctx: &EvalContext<'_>,
) -> Result<BoundedDomain, ProtocolRefusal> {
    if let ValueType::Reference(object_type) = &package.over_type {
        let refused = || ProtocolRefusal::OverBinding {
            parameter: "over".to_owned(),
            object: over.key.clone(),
        };
        let instances = model
            .hyper_bindable(object_type, ctx.bounds(), ctx.builder())
            .map_err(|failure| over_binding_failure(failure, refused))?;
        if !instances.contains(over) {
            return Err(refused());
        }
        let reference = model
            .written_reference(object_type.clone(), over, ctx.bounds(), ctx.builder())?
            .map_err(|_| ProtocolRefusal::fault("a-package-over-reference-resolves"))?;
        return Ok(BoundedDomain::single(Value::Reference(reference)));
    }
    if !model
        .enumerates(&package.over_type, ctx)
        .map_err(ProtocolRefusal::from)?
    {
        return Err(ProtocolRefusal::Unsupported(
            Unsupported::UnenumerableRecord,
        ));
    }
    model
        .bounded_domain(&package.over_type, &[], ctx)
        .map_err(ProtocolRefusal::from)
}

/// Retain the actual declared population selected by the ORIGINAL admitted
/// subject, while that native constructor still borrows it. Lookup uses only
/// its explicit declaration key, never membership of an equal reference.
/// The private index remains tied to this immutable original ModelSystem.
#[implements("FR-125-AC-9")]
fn selected_over_population(
    model: &ModelSystem<'_>,
    over_values: &BoundedDomain,
    over: &ModelInstance,
) -> Result<Option<usize>, ProtocolRefusal> {
    if !matches!(over_values.stored_single(), Some(Value::Reference(_))) {
        return Ok(None);
    }
    model
        .populations()
        .iter()
        .position(|population| population.key == over.population)
        .map(Some)
        .ok_or_else(|| {
            ProtocolRefusal::fault("a-validated-over-population-is-an-original-model-declaration")
        })
}

/// The static potential or initial contracted footprints of each weak
/// parallel. Runtime enabled classification uses the live thread observations.
///
/// # Errors
///
/// [`ProtocolRefusal`] when `memory` does not resolve the protocol's
/// outermost `parallel` controls; [`ProtocolRefusal::OverBinding`] when a
/// reference-typed `over` input is bound to an object outside its universe;
/// for a construct this system does not step; when an attempt's
/// application has no footprint; and [`ProtocolRefusal::NodeFootprint`] when
/// the constraint of an `event`, `effect`, `commit`, `send` or `receive`
/// node of a weak `parallel` reads through a form with no footprint rule.
#[implements("FR-220-AC-16", "FR-224-AC-7", "FR-224-AC-8", "FR-226-AC-1")]
pub fn classify_accesses(
    model: &ModelSystem<'_>,
    protocol: &CheckedProtocol,
    memory: &ResolvedMemory,
    over: &ModelInstance,
    capacities: &[CapacityBinding],
    mode: ClassificationMode,
    ctx: &mut EvalContext<'_>,
) -> Result<WeakAccesses, ProtocolRefusal> {
    let governing = memory
        .governing(protocol)
        .map_err(ProtocolRefusal::Memory)?;
    let capacities = Capacities::admit(protocol, capacities).map_err(ProtocolRefusal::Capacity)?;
    let program = Program::new(model, protocol, &capacities, ctx)?;
    let mut accesses = WeakAccesses::default();
    let over_values = over_values(model, protocol, over, ctx)?;
    if !governing.values().any(|model| model.is_weak()) {
        return Ok(accesses);
    }
    let first_model = model.precheck_observation(ctx)?;
    for index in 0..over_values.len() {
        let Some(over) = over_values.nth(index, ctx)? else {
            break;
        };
        accesses.extend(access::classify(
            model,
            protocol,
            &program,
            &governing,
            access::Over {
                initial: first_model,
                value: &over,
            },
            mode,
            ctx,
        )?);
    }
    Ok(accesses)
}

/// FR-226 (ADR-025 MX-4): EN-1's pre-check of the load-buffering shapes of
/// `protocol` under `memory`, one per distinct (load, store) pair of a
/// `parallel` resolved to `ra`, in ascending order. A subject resolving no
/// `parallel` to `ra` has none.
///
/// # Errors
///
/// As [`classify_accesses`].
#[implements("FR-226-AC-1")]
pub fn load_buffering_shapes(
    model: &ModelSystem<'_>,
    protocol: &CheckedProtocol,
    memory: &ResolvedMemory,
    over: &ModelInstance,
    capacities: &[CapacityBinding],
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<LoadBufferingShape>, ProtocolRefusal> {
    let governing = memory
        .governing(protocol)
        .map_err(ProtocolRefusal::Memory)?;
    if !governing
        .values()
        .any(|model| *model == filament_semantic_value::memory::MemoryModelName::Ra)
    {
        return Ok(Vec::new());
    }
    let admitted = Capacities::admit(protocol, capacities).map_err(ProtocolRefusal::Capacity)?;
    let program = Program::new(model, protocol, &admitted, ctx)?;
    let accesses = classify_accesses(
        model,
        protocol,
        memory,
        over,
        capacities,
        ClassificationMode::Contracted,
        ctx,
    )?;
    Ok(
        access::load_buffering_shapes(&program, &governing, &accesses)?
            .into_iter()
            .collect(),
    )
}

/// FR-220, FR-940: classify weak-memory accesses from an admitted package
/// protocol program, without a source `CheckedProtocol`.
#[implements("FR-1048-AC-5", "FR-1048-AC-8")]
#[implements("FR-220-AC-16", "FR-224-AC-7", "FR-224-AC-8", "FR-882-AC-3")]
pub fn classify_package_accesses(
    model: &ModelSystem<'_>,
    program: &PackageProtocolProgram<'_>,
    over: &ModelInstance,
    mode: ClassificationMode,
    capacities: &Capacities,
    ctx: &mut EvalContext<'_>,
) -> Result<WeakAccesses, ProtocolRefusal> {
    let governing = program
        .governing_models()
        .map_err(ProtocolRefusal::Memory)?;
    let runtime = Program::new_package(model, program, capacities, ctx)?;
    if !governing.values().any(|resolved| resolved.is_weak()) {
        return Ok(WeakAccesses::default());
    }
    let values = package_over_values(model, program, over, ctx)?;
    let first = model.precheck_observation(ctx)?;
    let mut accesses = WeakAccesses::default();
    for index in 0..values.len() {
        let Some(value) = values.nth(index, ctx)? else {
            break;
        };
        accesses.extend(access::classify_package(
            model,
            &runtime,
            program,
            &governing,
            access::Over {
                initial: first,
                value: &value,
            },
            mode,
            ctx,
        )?);
    }
    Ok(accesses)
}

/// FR-226, FR-940: load-buffering shapes of an admitted package protocol
/// under `ra`, preserving the same access and program-order rules as source.
#[implements("FR-882-AC-3")]
#[implements("FR-226-AC-1")]
pub fn package_load_buffering_shapes(
    model: &ModelSystem<'_>,
    program: &PackageProtocolProgram<'_>,
    over: Option<&Value>,
    capacities: &Capacities,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<LoadBufferingShape>, ProtocolRefusal> {
    let governing = program
        .governing_models()
        .map_err(ProtocolRefusal::Memory)?;
    if !governing
        .values()
        .any(|model| *model == filament_semantic_value::memory::MemoryModelName::Ra)
    {
        return Ok(Vec::new());
    }
    let runtime = Program::new_package(model, program, capacities, ctx)?;
    let mut accesses = WeakAccesses::default();
    let classify = |over: &Value, ctx: &mut EvalContext<'_>| {
        access::classify_package(
            model,
            &runtime,
            program,
            &governing,
            access::Over {
                initial: model.precheck_observation(ctx)?,
                value: over,
            },
            ClassificationMode::Contracted,
            ctx,
        )
    };
    // `over` is the subject's reference; `None` is a scalar `over`, which
    // ranges over its bounded domain (FR-882-AC-3).
    match over {
        Some(over) => accesses.extend(classify(over, ctx)?),
        None => {
            let domain = model
                .bounded_domain(&program.over_type, &[], ctx)
                .map_err(ProtocolRefusal::from)?;
            for index in 0..domain.len() {
                let Some(over) = domain.nth(index, ctx)? else {
                    break;
                };
                accesses.extend(classify(&over, ctx)?);
            }
        }
    }
    Ok(
        access::load_buffering_shapes(&runtime, &governing, &accesses)?
            .into_iter()
            .collect(),
    )
}

#[cfg(feature = "test-support")]
type EnabledObservations = (BTreeSet<Location>, Vec<(u64, ThreadPath, WeakAttempt)>);

/// One bounded protocol expansion together with its terminal classification.
pub type ProtocolSuccessorsAndTerminal<M> = (
    Expansion<ProtocolTransition, ProtocolState<M>, ModelFinding>,
    TerminalClass,
);

/// FR-215: the transition system of a protocol subject.
pub struct ProtocolSystem<'a, M: MemoryModel> {
    model: ModelSystem<'a>,
    #[cfg(feature = "test-support")]
    constructed_initial: std::sync::atomic::AtomicU64,
    evaluator: &'a dyn ModelEvaluator,
    protocol: Option<&'a CheckedProtocol>,
    protocol_name: String,
    program: Program<'a>,
    /// The admitted package execution form, when this system was built from
    /// package nodes rather than a source `CheckedProtocol`.
    package_program: Option<PackageProtocolProgram<'a>>,
    /// The package route's model admission inputs for current slot observations.
    package_subject: Option<&'a ProtocolSubject<'a>>,
    /// A loop proof item is a product of the ordinary protocol state with
    /// the prior decision value for exactly one repeat invocation.
    loop_proof_target: Option<ProtocolLoopProofTarget>,
    memory: M,
    /// The per-channel queue occupancy bound supplied by model checking.
    channel_message_bound: Option<u64>,
    /// An explicit delivery read set for cycle exploration; `None` keeps
    /// the concrete transition system used by execution and replay.
    delivery_reads: Option<BTreeSet<String>>,
    /// An explicit message identity read set for cycle exploration.
    message_reads: Option<BTreeSet<String>>,
    visited_quotient: bool,
    /// Explicit business-effect identity reads for cycle-key construction.
    effect_reads: EffectReads,
    /// The model governing each `parallel`: its outermost `parallel`'s
    /// resolved model (FR-219, ADR-025 MM-3).
    governing: BTreeMap<filament_checked::model::protocol::ProtocolNodeId, MemoryModelName>,
    /// Static weak-parallel ancestors of each protocol control, inner first.
    weak_ancestors:
        BTreeMap<filament_checked::model::protocol::ProtocolNodeId, Vec<access::WeakAncestor>>,
    /// Static paths of weak parallel controls, for filtering branch steps.
    weak_parallel_paths: BTreeSet<String>,
    /// Attempts grouped by their exact outer-to-inner weak branch context.
    attempts_by_weak_context:
        BTreeMap<Vec<(String, String)>, Vec<filament_checked::model::protocol::ProtocolNodeId>>,
    /// Inspection of the original operation-contract precheck.
    #[cfg(feature = "test-support")]
    initial_contracted: WeakAccesses,
    /// EN-1's potential footprints, used to reserve memory backing for
    /// operations that may become enabled (ADR-025 MA-1).
    potential: WeakAccesses,
    /// The shared locations some attempt accesses with no `ordering`: those
    /// with a race summary (ADR-025 DR-3).
    non_atomic: BTreeSet<Location>,
    /// The finite domain of the `over` input. Object inputs have one bound
    /// value; finite scalar inputs have one entry for each value.
    over_values: BoundedDomain,
    /// Actual declaration row selected from subject.over.population at the
    /// ORIGINAL successful native constructor. No reference/type/value match
    /// can recover this P after that explicit admitted selection is dropped.
    /// This private retained-array index is never emitted as native identity.
    selected_over_population: Option<usize>,
    /// Each static role's binding: role name, then model identity.
    roles: Vec<(String, String)>,
    /// Static roles bound to a whole model, retained in terminal keys.
    whole_model_roles: Vec<(String, String)>,
    /// The objects of each replicated role's population in the subject's
    /// universe (ADR-027 RR-1), by the role's index in the program.
    universes: Vec<Vec<ObjectReference>>,
    /// The instance bound of `activation on each` (ADR-027 AE-4).
    max_live_instances: u64,
    /// The model locations each application of an attempt reads and
    /// writes, by attempt node and transition identity: a function of the
    /// two alone, derived once per run.
    model_footprints: std::sync::Mutex<ModelFootprints>,
}

/// The part of a checked repeat's loop proof selected by an EN-1 item.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProtocolLoopProofKind {
    /// Check the invariant at every repeat decision.
    Invariant,
    /// Check the variant on every completed iteration.
    Termination,
}

/// One repeat-specific loop proof obligation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProtocolLoopProofTarget {
    /// The checked repeat node.
    pub repeat: filament_checked::model::protocol::ProtocolNodeId,
    /// The obligation to discharge.
    pub kind: ProtocolLoopProofKind,
}

/// Why a protocol loop-proof item failed at a reachable decision.
#[derive(Clone, Debug)]
pub enum ProtocolLoopProofFailure {
    /// The invariant evaluated to false.
    InvariantFalse,
    /// The invariant or variant was undefined.
    Undefined,
    /// The variant did not strictly decrease across a back edge.
    VariantDidNotDecrease,
    /// The first value of a back edge violated the nonnegative floor.
    VariantBelowFloor,
    /// A semantic family result was incomplete.
    FamilyIncomplete(fsl_foundation::semantic_incomplete::SharedSemanticIncomplete),
    /// The checked body refused evaluation.
    EvaluationRefused,
}

/// A concrete loop-proof refutation found while expanding a state.
#[derive(Clone, Debug)]
pub struct ProtocolLoopProofViolation {
    /// The checked repeat node.
    pub repeat: filament_checked::model::protocol::ProtocolNodeId,
    /// The obligation that failed.
    pub kind: ProtocolLoopProofKind,
    /// The failure.
    pub failure: ProtocolLoopProofFailure,
}

/// Flatten a checked integer or integer tuple variant into its ordered
/// components and declared component types.
fn loop_variant_components<'v>(
    value: &'v Value,
    value_type: &'v ValueType,
    typing: &'v encode::Typing<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Vec<(&'v Integer, &'v ValueType)>>, Stop> {
    Ok(match value_type {
        ValueType::Integer | ValueType::Int(_) => match value {
            Value::Integer(value) => Some(vec![(value, value_type)]),
            _ => None,
        },
        ValueType::Composite(key) => {
            let Value::Composite(value) = value else {
                return Ok(None);
            };
            let Some(types) = typing.tuple_types(key, bounds, storage)? else {
                return Ok(None);
            };
            if value.slots().len() != types.len() {
                return Ok(None);
            }
            let mut components = Vec::with_capacity(types.len());
            for (slot, value_type) in value.slots().iter().zip(types) {
                let filament_exact::FieldValue::Present(value) = slot else {
                    return Ok(None);
                };
                let (Value::Integer(value), ValueType::Integer | ValueType::Int(_)) =
                    (value, value_type)
                else {
                    return Ok(None);
                };
                components.push((value, value_type));
            }
            Some(components)
        }
        _ => None,
    })
}

/// The lexicographic comparison of `left` and `right`, with `None` for a
/// value that does not match the checked integer/tuple shape.
fn compare_loop_variants(
    left: &Value,
    right: &Value,
    value_type: &ValueType,
    typing: encode::Typing<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<std::cmp::Ordering>, Stop> {
    let (Some(left), Some(right)) = (
        loop_variant_components(left, value_type, &typing, bounds, storage)?,
        loop_variant_components(right, value_type, &typing, bounds, storage)?,
    ) else {
        return Ok(None);
    };
    if left.len() != right.len() {
        return Ok(None);
    }
    for ((left, _), (right, _)) in left.iter().zip(right.iter()) {
        let ordering = left.cmp(right);
        if ordering != std::cmp::Ordering::Equal {
            return Ok(Some(ordering));
        }
    }
    Ok(Some(std::cmp::Ordering::Equal))
}

/// Whether each component of the first-decision variant meets its
/// nonnegative floor, including the type-level nonnegative lower bound.
fn loop_variant_floor_holds(
    value: &Value,
    value_type: &ValueType,
    typing: encode::Typing<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    let Some(components) = loop_variant_components(value, value_type, &typing, bounds, storage)?
    else {
        return Ok(false);
    };
    Ok(components.iter().all(|(value, value_type)| {
        let type_proves_floor =
            matches!(value_type, ValueType::Int(interval) if !interval.lower().is_negative());
        type_proves_floor || !value.is_negative()
    }))
}

/// The model locations of each application of an attempt, by attempt node
/// and transition identity.
type ModelFootprints = BTreeMap<
    (
        filament_checked::model::protocol::ProtocolNodeId,
        filament_semantic_value::model_transition::ModelTransition,
    ),
    std::sync::Arc<ModelFootprint>,
>;

/// The model locations one application of an attempt reads and writes, its
/// protocol locations left out.
struct ModelFootprint {
    reads: BTreeSet<Location>,
    writes: BTreeSet<Location>,
}

/// ADR-027 AE-4: the published default of `max_live_instances`.
pub const DEFAULT_MAX_LIVE_INSTANCES: u64 = 3;

/// Whether `protocol` activates `on each`, so that a run over it is bound by
/// `max_live_instances` and every verdict states that bound (ADR-027 AE-4).
pub fn activates_on_each(protocol: &CheckedProtocol) -> bool {
    matches!(
        protocol.obligations().activation(),
        CheckedActivation::OnEach { .. }
    )
}

/// Whether the selected source or admitted protocol starts an instance for
/// each trigger record, requiring the stated live-instance bound.
#[implements("FR-226-AC-9")]
pub fn definition_activates_on_each(
    definition: &crate::simulation::model::ProtocolDefinition<'_>,
) -> bool {
    use crate::simulation::model::ProtocolDefinition;
    match definition {
        ProtocolDefinition::Source(protocol) => activates_on_each(protocol),
        ProtocolDefinition::Package(form) => {
            form.protocol.activation_kind()
                == fsl_package_read::protocol_view::ClauseActivation::Each
        }
    }
}

/// The `max_live_instances` a request that sets `requested` runs with
/// (ADR-027 AE-4): the request's value, else the published default.
pub const fn live_instance_bound(requested: Option<u64>) -> u64 {
    match requested {
        Some(bound) => bound,
        None => DEFAULT_MAX_LIVE_INSTANCES,
    }
}

impl<'a, M: MemoryModel> ProtocolSystem<'a, M> {
    /// Lend the original protocol step context and materialized model row as
    /// one C4 observation. A root or terminal stutter has no transition.
    #[implements("FR-1097-AC-10", "FSpec-FR-828-AC-3")]
    pub fn c4_observation<'state>(
        &'state self,
        state: &'state ProtocolState<M>,
        transition: Option<&ProtocolTransition>,
    ) -> Result<C4MaterializedPosition<'state>, BorrowedPredicateError> {
        let issuer = self.model.check_c4_owner(&state.model)?;
        let step = if let Some(transition) = transition {
            match (&transition.c4_visit, &state.c4_visit) {
                (Some(step), Some(row)) if Arc::ptr_eq(step, row) => Some(Arc::clone(row)),
                _ => {
                    return Err(AtomStop::Fault(InternalFault::new(
                        "protocol-c4",
                        "foreign-materialized-successor",
                    ))
                    .into());
                }
            }
        } else {
            self.step_position(None).map(Arc::new)
        };
        Ok(C4MaterializedPosition {
            issuer,
            row: self.atom_state(state),
            step,
        })
    }

    /// Produce the bounded discrete successors and issue C4 custody for each pair.
    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn c4_successors(
        &self,
        state: &ProtocolState<M>,
        identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<
        Bounded<ProtocolTransition, ProtocolState<M>>,
        crate::simulation::model::ModelKeyExpansionError,
    > {
        self.model.check_c4_owner(&state.model).map_err(|_| {
            crate::simulation::model::ModelKeyExpansionError::Expansion(
                ProtocolRefusal::fault("foreign-materialized-protocol-parent").into(),
            )
        })?;
        let (mut expansion, cut) = self.successors_bounded_with_identity(state, identity, ctx)?;
        for (transition, child) in &mut expansion.successors {
            let step = self.step_position(Some(transition)).ok_or_else(|| {
                crate::simulation::model::ModelKeyExpansionError::Expansion(
                    ProtocolRefusal::fault("materialized-protocol-step-position").into(),
                )
            })?;
            let observation = Arc::new(step);
            transition.c4_visit = Some(Arc::clone(&observation));
            child.c4_visit = Some(observation);
        }
        Ok((expansion, cut))
    }

    #[cfg(test)]
    pub(super) fn set_empty_over_values_for_test(&mut self) {
        self.over_values = crate::simulation::model::BoundedDomain::empty_for_test();
    }

    /// Capture the compact data needed to restore a protocol state without
    /// evaluating its successors again.
    #[implements("FR-126-AC-32")]
    pub fn reconstruction(
        &self,
        state: &ProtocolState<M>,
    ) -> Result<ProtocolStateReconstruction<M::Component>, filament_canonical::Error> {
        self.reconstruction_with_identity(state, identity_limits())
    }

    /// Retain the operation canonical identity allowance during reconstruction.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn reconstruction_with_identity(
        &self,
        state: &ProtocolState<M>,
        identity: IdentityLimits,
    ) -> Result<ProtocolStateReconstruction<M::Component>, filament_canonical::Error> {
        Ok(ProtocolStateReconstruction {
            model_key: filament_canonical::to_vec(
                &self.model.key(&state.model),
                filament_canonical::Limits::new(identity.input_bytes),
            )?,
            instances: state.instances.clone(),
            memory: state.memory.clone(),
            over: state.over.clone(),
            initial_findings: state.initial_findings.clone(),
        })
    }

    /// Restore a protocol state from metadata captured at its admission.
    #[implements("FR-126-AC-32")]
    pub fn restore_reconstruction(
        &self,
        reconstruction: &ProtocolStateReconstruction<M::Component>,
        ctx: &EvalContext<'_>,
    ) -> Result<ProtocolState<M>, crate::simulation::model::ModelRestoreError> {
        self.restore_reconstruction_with_identity(reconstruction, identity_limits(), ctx)
    }

    /// Retain the operation canonical identity allowance during reconstruction.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn restore_reconstruction_with_identity(
        &self,
        reconstruction: &ProtocolStateReconstruction<M::Component>,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<ProtocolState<M>, crate::simulation::model::ModelRestoreError> {
        let model = self.model.restore_state_key_for_reconstruction(
            &reconstruction.model_key,
            identity,
            ctx,
        )?;
        Ok(ProtocolState {
            model,
            instances: reconstruction.instances.clone(),
            memory: reconstruction.memory.clone(),
            over: reconstruction.over.clone(),
            initial_findings: reconstruction.initial_findings.clone(),
            c4_visit: None,
        })
    }

    #[cfg(feature = "test-support")]
    /// The number of protocol initial states constructed so far, counted as
    /// each one is built from a model initial state.
    #[implements("FR-126-AC-26")]
    pub fn constructed_initial_count(&self) -> u64 {
        self.constructed_initial
            .load(std::sync::atomic::Ordering::Relaxed)
    }
    /// FR-205 "Subject": build the protocol subject's system over the
    /// admitted `model` of the subject's model subject, with the memory
    /// model `memory` for its resolved models (FR-219). Initial protocol
    /// states (FO-3) settle as the caller pulls them. EN-1's pre-check runs first: a weak
    /// `parallel` whose join is not `all` with no `outstanding` clause, and
    /// an attempt instance that is not one access under its weak model,
    /// refuse with [`ProtocolRefusal::WeakAccessShape`] (FR-220 "Access
    /// shape").
    ///
    /// # Errors
    ///
    /// [`ProtocolRefusal`] as FR-205 "Subject" states, for a resolved model
    /// `memory` does not implement, for a weak access shape, or for a
    /// construct this system does not step.
    pub fn new(
        model: ModelSystem<'a>,
        subject: &ProtocolSubject<'a>,
        memory: M,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, ProtocolRefusal> {
        Self::new_with_loop_proof(model, subject, memory, None, ctx)
    }

    /// FR-730: build a proof-product protocol system for one repeat item.
    /// The target is installed before initial states settle, so decisions at
    /// the first reachable state participate in the obligation.
    #[implements("FR-205-AC-1", "FR-205-AC-18")]
    pub fn new_with_loop_proof(
        model: ModelSystem<'a>,
        subject: &ProtocolSubject<'a>,
        memory: M,
        loop_proof_target: Option<ProtocolLoopProofTarget>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, ProtocolRefusal> {
        Self::new_with_model_recovery(
            model,
            subject,
            memory,
            loop_proof_target,
            ctx,
            |result, _model| result,
        )
    }

    /// Construct this native system while preserving the original admitted model
    /// on every construction failure. The callback receives the actual model
    /// only on failure; successful construction owns it in the system instead.
    /// No model is cloned or normalized again, and the callback allocates nothing.
    #[implements("FR-226-AC-13")]
    #[implements("FR-125-AC-9")]
    pub fn new_with_model_recovery<R>(
        model: ModelSystem<'a>,
        subject: &ProtocolSubject<'a>,
        memory: M,
        loop_proof_target: Option<ProtocolLoopProofTarget>,
        ctx: &mut EvalContext<'_>,
        finish: impl FnOnce(Result<Self, ProtocolRefusal>, Option<ModelSystem<'a>>) -> R,
    ) -> R {
        Self::new_with_preparation_recovery(
            model,
            subject,
            memory,
            loop_proof_target,
            ctx,
            |result, recovered| finish(result, recovered.map(ProtocolPreparation::into_model)),
        )
    }

    /// The same native constructor, preserving its actual model and optional
    /// execution products in one opaque owner after refusal. The callback
    /// cannot pair those products with a different model. Early failure has
    /// no invented Program or role-universe result.
    #[implements("FR-226-AC-13", "FR-226-AC-16", "FR-125-AC-9")]
    #[implements("FR-220-AC-16", "FR-224-AC-7", "FR-224-AC-8")]
    pub fn new_with_preparation_recovery<R>(
        model: ModelSystem<'a>,
        subject: &ProtocolSubject<'a>,
        memory: M,
        loop_proof_target: Option<ProtocolLoopProofTarget>,
        ctx: &mut EvalContext<'_>,
        finish: impl FnOnce(Result<Self, ProtocolRefusal>, Option<ProtocolPreparation<'a>>) -> R,
    ) -> R {
        let mut owned_model = Some(model);
        let mut owned_execution = None;
        let result = (|| {
            let model = owned_model
                .as_ref()
                .expect("construction retains its model until success");
            let evaluator = subject.model.simulation.input.evaluator;
            let protocol = evaluator.protocol(&subject.protocol).ok_or_else(|| {
                ProtocolRefusal::UnknownProtocol {
                    protocol: subject.protocol.clone(),
                }
            })?;
            let mut roles = Vec::new();
            let mut whole_model_roles = Vec::new();
            for role in protocol.roles().iter().filter(|role| !role.replicated()) {
                if role.context().is_none() {
                    if subject
                        .roles
                        .iter()
                        .any(|binding| binding.role == role.name())
                    {
                        return Err(ProtocolRefusal::RoleMapping {
                            role: role.name().to_owned(),
                        });
                    }
                    let Some(model) = role.model_selection() else {
                        return Err(ProtocolRefusal::RoleMapping {
                            role: role.name().to_owned(),
                        });
                    };
                    let binding = (role.name().to_owned(), model.to_owned());
                    roles.push(binding.clone());
                    whole_model_roles.push(binding);
                    continue;
                }
                let binding = subject
                    .roles
                    .iter()
                    .find(|binding| binding.role == role.name())
                    .ok_or_else(|| ProtocolRefusal::RoleMapping {
                        role: role.name().to_owned(),
                    })?;
                let admits = role
                    .context()
                    .and_then(|context| model.declaring_package(context.clone()))
                    .is_some_and(|declaring| declaring == binding.model);
                if !admits {
                    return Err(ProtocolRefusal::RoleMapping {
                        role: role.name().to_owned(),
                    });
                }
                roles.push((role.name().to_owned(), binding.model.clone()));
            }
            // FSL FR-1033-AC-5: a binding naming no role of the protocol is not one
            // the protocol admits.
            if let Some(unknown) = subject.roles.iter().find(|binding| {
                !protocol
                    .roles()
                    .iter()
                    .any(|role| role.name() == binding.role)
            }) {
                return Err(ProtocolRefusal::RoleMapping {
                    role: unknown.role.clone(),
                });
            }
            let over_values = over_values(model, protocol, &subject.over, ctx)?;
            let selected_over_population =
                selected_over_population(model, &over_values, &subject.over)?;
            let governing = subject
                .memory
                .governing(protocol)
                .map_err(ProtocolRefusal::Memory)?;
            let implemented = memory.models();
            if governing
                .values()
                .any(|resolved| !implemented.contains(resolved))
            {
                return Err(ProtocolRefusal::Unsupported(Unsupported::WeakMemory));
            }
            let capacities = Capacities::admit(protocol, &subject.capacities)
                .map_err(ProtocolRefusal::Capacity)?;
            let program = Program::new(model, protocol, &capacities, ctx)?;
            owned_execution = Some(preparation::Execution {
                evaluator,
                protocol: Some(protocol),
                package_program: None,
                package_subject: None,
                program,
                governing,
                over_values,
                selected_over_population,
                roles,
                whole_model_roles,
            });
            let prepared = owned_execution
                .as_ref()
                .expect("construction retains its actual execution products");
            let program = &prepared.program;
            let governing = &prepared.governing;
            let over_values = &prepared.over_values;
            let mut contracted = WeakAccesses::default();
            let mut weak = WeakAccesses::default();
            if governing.values().any(|model| model.is_weak()) {
                let first_model = model.precheck_observation(ctx)?;
                for index in 0..over_values.len() {
                    let Some(over) = over_values.nth(index, ctx)? else {
                        break;
                    };
                    contracted.extend(access::classify(
                        model,
                        protocol,
                        program,
                        governing,
                        access::Over {
                            initial: first_model,
                            value: &over,
                        },
                        ClassificationMode::Contracted,
                        ctx,
                    )?);
                    weak.extend(access::classify(
                        model,
                        protocol,
                        program,
                        governing,
                        access::Over {
                            initial: first_model,
                            value: &over,
                        },
                        access::ClassificationMode::Potential,
                        ctx,
                    )?);
                }
            }
            let weak_ancestors = access::weak_ancestors(program, governing)?;
            let mut weak_parallel_paths = BTreeSet::new();
            for (node, model) in governing {
                if model.is_weak()
                    && program.control(*node)?.step
                        == filament_checked::model::protocol::ControlStep::Parallel
                {
                    weak_parallel_paths.insert(program.text(*node)?.to_owned());
                }
            }
            let mut attempts_by_weak_context = BTreeMap::new();
            for node in program.attempts.keys() {
                let Some(ancestors) = weak_ancestors.get(node) else {
                    return Err(ProtocolRefusal::fault("an-attempt-has-weak-ancestors"));
                };
                let context = ancestors
                    .iter()
                    .rev()
                    .filter(|ancestor| ancestor.is_branch_context)
                    .map(|ancestor| (ancestor.path.clone(), ancestor.branch.clone()))
                    .collect::<Vec<_>>();
                if !context.is_empty() {
                    attempts_by_weak_context
                        .entry(context)
                        .or_insert_with(Vec::new)
                        .push(*node);
                }
            }
            if let Some(target) = loop_proof_target {
                if !program
                    .repeat(target.repeat)
                    .is_ok_and(|repeat| repeat.proof.is_some())
                {
                    return Err(ProtocolRefusal::fault(
                        "a-loop-proof-target-names-a-checked-loop-proof",
                    ));
                }
            }
            let universes = Self::role_universes(model, program, ctx)?;
            let prepared = owned_execution
                .take()
                .expect("construction moves its actual execution products once");
            let system = Self {
                model: owned_model
                    .take()
                    .expect("construction moves its model once"),
                evaluator: prepared.evaluator,
                protocol: prepared.protocol,
                protocol_name: protocol.name().to_owned(),
                program: prepared.program,
                package_program: prepared.package_program,
                package_subject: prepared.package_subject,
                loop_proof_target,
                memory,
                channel_message_bound: None,
                delivery_reads: None,
                message_reads: None,
                visited_quotient: false,
                effect_reads: EffectReads::none(),
                governing: prepared.governing,
                weak_ancestors,
                weak_parallel_paths,
                attempts_by_weak_context,
                non_atomic: weak.non_atomic(),
                potential: weak,
                #[cfg(feature = "test-support")]
                initial_contracted: contracted,
                over_values: prepared.over_values,
                selected_over_population: prepared.selected_over_population,
                roles: prepared.roles,
                whole_model_roles: prepared.whole_model_roles,
                universes,
                max_live_instances: DEFAULT_MAX_LIVE_INSTANCES,
                model_footprints: std::sync::Mutex::default(),
                #[cfg(feature = "test-support")]
                constructed_initial: std::sync::atomic::AtomicU64::new(0),
            };
            Ok(system)
        })();
        let recovered = owned_model.map(|model| ProtocolPreparation {
            model,
            execution: owned_execution,
        });
        finish(result, recovered)
    }

    /// FR-940: build the sequence, weak-parallel, attempt and finish
    /// transition system directly from the admitted package protocol form.
    /// The checked package node identities remain the expression and
    /// operation authority throughout execution.
    pub fn new_package(
        model: ModelSystem<'a>,
        subject: &'a ProtocolSubject<'a>,
        memory: M,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, ProtocolRefusal> {
        Self::new_package_with_loop_proof(model, subject, memory, None, ctx)
    }

    /// Build the admitted package protocol product for one checker proof item.
    ///
    /// # Errors
    /// Refuses an unsupported proof form or a target without an admitted proof.
    #[implements("FR-125-AC-9", "FR-896-AC-7")]
    #[implements("FR-1048-AC-4", "FR-1048-AC-5", "FR-1048-AC-8")]
    #[implements("FR-205-AC-1", "FR-205-AC-18")]
    pub fn new_package_with_loop_proof(
        model: ModelSystem<'a>,
        subject: &'a ProtocolSubject<'a>,
        memory: M,
        loop_proof_target: Option<ProtocolLoopProofTarget>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, ProtocolRefusal> {
        Self::new_package_with_model_recovery(
            model,
            subject,
            memory,
            loop_proof_target,
            ctx,
            |result, _model| result,
        )
    }

    /// Construct this native system while preserving the original admitted model
    /// on every construction failure. The callback receives the actual model
    /// only on failure; successful construction owns it in the system instead.
    /// No model is cloned or normalized again, and the callback allocates nothing.
    #[implements("FR-226-AC-13")]
    #[implements("FR-125-AC-9")]
    pub fn new_package_with_model_recovery<R>(
        model: ModelSystem<'a>,
        subject: &'a ProtocolSubject<'a>,
        memory: M,
        loop_proof_target: Option<ProtocolLoopProofTarget>,
        ctx: &mut EvalContext<'_>,
        finish: impl FnOnce(Result<Self, ProtocolRefusal>, Option<ModelSystem<'a>>) -> R,
    ) -> R {
        Self::new_package_with_preparation_recovery(
            model,
            subject,
            memory,
            loop_proof_target,
            ctx,
            |result, recovered| finish(result, recovered.map(ProtocolPreparation::into_model)),
        )
    }

    /// The same native constructor, preserving its actual model and optional
    /// execution products in one opaque owner after refusal. The callback
    /// cannot pair those products with a different model. Early failure has
    /// no invented Program or role-universe result.
    #[implements("FR-226-AC-13", "FR-226-AC-16", "FR-125-AC-9")]
    #[implements("FR-220-AC-16", "FR-224-AC-7", "FR-224-AC-8")]
    pub fn new_package_with_preparation_recovery<R>(
        model: ModelSystem<'a>,
        subject: &'a ProtocolSubject<'a>,
        memory: M,
        loop_proof_target: Option<ProtocolLoopProofTarget>,
        ctx: &mut EvalContext<'_>,
        finish: impl FnOnce(Result<Self, ProtocolRefusal>, Option<ProtocolPreparation<'a>>) -> R,
    ) -> R {
        let mut owned_model = Some(model);
        let mut owned_execution = None;
        let result = (|| {
            let model = owned_model
                .as_ref()
                .expect("construction retains its model until success");
            let input = &subject.model.simulation.input;
            let form = input
                .protocol_definition(&subject.protocol)
                .and_then(|definition| match definition {
                    super::model::ProtocolDefinition::Package(form) => Some(form),
                    super::model::ProtocolDefinition::Source(_) => None,
                })
                .ok_or_else(|| ProtocolRefusal::UnknownProtocol {
                    protocol: subject.protocol.clone(),
                })?;
            let capacities =
                Capacities::admit_input(input, &subject.protocol, &subject.capacities)?;
            let package =
                PackageProtocolProgram::with_memory(input, *form, subject.memory.clone(), ctx)
                    .map_err(PackageProgramRefusal::into_protocol)?;
            let mut roles = Vec::new();
            let mut whole_model_roles = Vec::new();
            for role in package.roles.iter().filter(|role| !role.replicated) {
                if role.whole_model {
                    if subject
                        .roles
                        .iter()
                        .any(|binding| binding.role == role.name)
                    {
                        return Err(ProtocolRefusal::RoleMapping {
                            role: role.name.clone(),
                        });
                    }
                    let binding = (role.name.clone(), role.model_package.clone());
                    roles.push(binding.clone());
                    whole_model_roles.push(binding);
                    continue;
                }
                let binding = subject
                    .roles
                    .iter()
                    .find(|binding| binding.role == role.name)
                    .ok_or_else(|| ProtocolRefusal::RoleMapping {
                        role: role.name.clone(),
                    })?;
                let admits = role
                    .model_identity
                    .as_ref()
                    .and_then(|identity| model.declaring_package(identity.clone()))
                    .is_some_and(|declaring| declaring == binding.model);
                if !admits {
                    return Err(ProtocolRefusal::RoleMapping {
                        role: role.name.clone(),
                    });
                }
                roles.push((role.name.clone(), binding.model.clone()));
            }
            if let Some(unknown) = subject
                .roles
                .iter()
                .find(|binding| !package.roles.iter().any(|role| role.name == binding.role))
            {
                return Err(ProtocolRefusal::RoleMapping {
                    role: unknown.role.clone(),
                });
            }
            let over_values = package_over_values(model, &package, &subject.over, ctx)?;
            let selected_over_population =
                selected_over_population(model, &over_values, &subject.over)?;
            let governing = package
                .governing_models()
                .map_err(ProtocolRefusal::Memory)?;
            let implemented = memory.models();
            if governing
                .values()
                .any(|resolved| !implemented.contains(resolved))
            {
                return Err(ProtocolRefusal::Unsupported(Unsupported::WeakMemory));
            }
            let program = Program::new_package(model, &package, &capacities, ctx)?;
            owned_execution = Some(preparation::Execution {
                evaluator: input.evaluator,
                protocol: None,
                package_program: Some(package),
                package_subject: Some(subject),
                program,
                governing,
                over_values,
                selected_over_population,
                roles,
                whole_model_roles,
            });
            let prepared = owned_execution
                .as_ref()
                .expect("construction retains its actual execution products");
            let package = prepared
                .package_program
                .as_ref()
                .expect("the original package constructor retains its package program");
            let program = &prepared.program;
            let governing = &prepared.governing;
            let over_values = &prepared.over_values;
            let mut contracted = WeakAccesses::default();
            let mut weak = WeakAccesses::default();
            if governing.values().any(|resolved| resolved.is_weak()) {
                let first_model = model.precheck_observation(ctx)?;
                for index in 0..over_values.len() {
                    let Some(over) = over_values.nth(index, ctx)? else {
                        break;
                    };
                    contracted.extend(access::classify_package(
                        model,
                        program,
                        package,
                        governing,
                        access::Over {
                            initial: first_model,
                            value: &over,
                        },
                        ClassificationMode::Contracted,
                        ctx,
                    )?);
                    weak.extend(access::classify_package(
                        model,
                        program,
                        package,
                        governing,
                        access::Over {
                            initial: first_model,
                            value: &over,
                        },
                        access::ClassificationMode::Potential,
                        ctx,
                    )?);
                }
            }
            let weak_ancestors = access::weak_ancestors(program, governing)?;
            let mut weak_parallel_paths = BTreeSet::new();
            for (node, resolved) in governing {
                if resolved.is_weak()
                    && program.control(*node)?.step
                        == filament_checked::model::protocol::ControlStep::Parallel
                {
                    weak_parallel_paths.insert(program.text(*node)?.to_owned());
                }
            }
            let mut attempts_by_weak_context = BTreeMap::new();
            for node in program.attempts.keys() {
                let Some(ancestors) = weak_ancestors.get(node) else {
                    return Err(ProtocolRefusal::fault("an-attempt-has-weak-ancestors"));
                };
                let context = ancestors
                    .iter()
                    .rev()
                    .filter(|ancestor| ancestor.is_branch_context)
                    .map(|ancestor| (ancestor.path.clone(), ancestor.branch.clone()))
                    .collect::<Vec<_>>();
                if !context.is_empty() {
                    attempts_by_weak_context
                        .entry(context)
                        .or_insert_with(Vec::new)
                        .push(*node);
                }
            }
            if let Some(target) = loop_proof_target {
                if !program
                    .repeat(target.repeat)
                    .is_ok_and(|repeat| repeat.proof.is_some())
                {
                    return Err(ProtocolRefusal::fault(
                        "a-loop-proof-target-names-an-admitted-loop-proof",
                    ));
                }
            }
            let universes = Self::role_universes(model, program, ctx)?;
            let prepared = owned_execution
                .take()
                .expect("construction moves its actual execution products once");
            let system = Self {
                model: owned_model
                    .take()
                    .expect("construction moves its model once"),
                evaluator: prepared.evaluator,
                protocol: prepared.protocol,
                protocol_name: subject.protocol.clone(),
                program: prepared.program,
                package_program: prepared.package_program,
                package_subject: prepared.package_subject,
                loop_proof_target,
                memory,
                channel_message_bound: None,
                delivery_reads: None,
                message_reads: None,
                visited_quotient: false,
                effect_reads: EffectReads::none(),
                governing: prepared.governing,
                weak_ancestors,
                weak_parallel_paths,
                attempts_by_weak_context,
                non_atomic: weak.non_atomic(),
                potential: weak,
                #[cfg(feature = "test-support")]
                initial_contracted: contracted,
                over_values: prepared.over_values,
                selected_over_population: prepared.selected_over_population,
                roles: prepared.roles,
                whole_model_roles: prepared.whole_model_roles,
                universes,
                max_live_instances: DEFAULT_MAX_LIVE_INSTANCES,
                model_footprints: std::sync::Mutex::default(),
                #[cfg(feature = "test-support")]
                constructed_initial: std::sync::atomic::AtomicU64::new(0),
            };
            Ok(system)
        })();
        let recovered = owned_model.map(|model| ProtocolPreparation {
            model,
            execution: owned_execution,
        });
        finish(result, recovered)
    }

    /// This system with `bound` as `max_live_instances` (ADR-027 AE-4), a
    /// bound on the explored state space and no part of the subject. An
    /// `activate` step is not expanded at a state with that many live
    /// instances.
    #[must_use]
    pub fn with_max_live_instances(mut self, bound: u64) -> Self {
        self.max_live_instances = bound;
        self
    }

    /// This system with a per-channel `max_messages` bound (FR-225-AC-6).
    /// A send offered to a full channel is left unexpanded before its
    /// overflow policy is applied.
    #[must_use]
    pub fn with_channel_message_bound(mut self, bound: u64) -> Self {
        self.channel_message_bound = Some(bound);
        self
    }

    /// Whether the checked protocol declares at least one channel.
    pub fn has_channels(&self) -> bool {
        !self.program.channels.is_empty()
    }

    /// The selected per-channel message bound, when model checking supplied one.
    pub fn channel_message_bound(&self) -> Option<u64> {
        self.channel_message_bound
    }

    /// An exact path can use only complete protocol expansions.
    pub(crate) fn checked_path_stop(&self, cut: &Cut) -> Option<ExpansionFailure> {
        use fsl_foundation::stop_record::StopRecord;
        use fsl_foundation::Setting;

        let configured = if cut.memory {
            self.memory.write_bound()
        } else if cut.messages {
            self.channel_message_bound
                .map(|bound| (Setting::ModelCheckMaxMessages, bound))
        } else if cut.instances {
            Some((Setting::ModelCheckMaxLiveInstances, self.max_live_instances))
        } else {
            return None;
        };
        Some(match configured {
            Some((setting, bound)) => ExpansionFailure::Stopped(StopRecord::search_limit(
                setting.name(),
                bound,
                u128::from(bound) + 1,
            )),
            None => ProtocolRefusal::fault("checked-protocol-path-cut-without-bound").into(),
        })
    }

    /// Whether any live instance holds an undelivered message on an
    /// exactly-once-premise channel.
    ///
    /// Global conformance uses this at `finish`: the protocol simulator
    /// retires an instance there, while FR-896 still owes the channel's
    /// exactly-once premise over the completed execution.
    pub fn has_pending_exactly_once_delivery(&self, state: &ProtocolState<M>) -> bool {
        state.instances.values().any(|instance| {
            instance.queues.iter().any(|(queue, entries)| {
                !entries.is_empty()
                    && self
                        .program
                        .channels
                        .get(queue.channel)
                        .is_some_and(|channel| {
                            channel.delivery
                                == filament_semantic_value::protocol::ChannelDelivery::ExactlyOncePremise
                        })
            })
        })
    }

    /// The first target-specific loop-proof failure carried by `state`, if
    /// any. Ordinary protocol systems never populate this field.
    pub fn loop_proof_violation<'s>(
        &self,
        state: &'s ProtocolState<M>,
    ) -> Option<&'s ProtocolLoopProofViolation> {
        state
            .instances
            .values()
            .find_map(|instance| instance.loop_proof_violation.as_ref())
    }

    /// The objects of each replicated role's population (ADR-027 RR-1): the
    /// objects of its object type in the subject's universe, in reference
    /// order.
    #[implements("FR-125-AC-9")]
    fn role_universes(
        model: &ModelSystem<'_>,
        program: &Program<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<Vec<ObjectReference>>, ProtocolRefusal> {
        let provision = preparation::LegacyRoleUniverses {
            bounds: ctx.bounds(),
            storage: ctx.builder(),
        };
        preparation::role_universes_using(model, program, &provision)
    }

    /// Pull roots only through the requested ordinal. Every earlier root
    /// must settle successfully, including on a missing-index request.
    ///
    /// # Errors
    /// Return the first construction refusal or the number of available roots.
    #[implements("FR-941-AC-16")]
    pub fn finite_replay_initial(
        &self,
        index: usize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<ProtocolState<M>, usize>, ProtocolRefusal> {
        let mut count = 0;
        let mut roots = self.initial_iter();
        while let Some(root) = roots.next_with(ctx) {
            let state = root?;
            if count == index {
                return Ok(Ok(state));
            }
            count += 1;
        }
        Ok(Err(count))
    }

    /// The `over` value at `index` of its finite domain, retained under
    /// `ctx` for the states built over it.
    ///
    /// # Errors
    /// The stop of building or retaining the value under `ctx`.
    fn over_at(
        &self,
        index: u128,
        ctx: &EvalContext<'_>,
    ) -> Result<StorageBox<Value>, ProtocolRefusal> {
        let value = self
            .over_values
            .nth(index, ctx)?
            .ok_or_else(|| ProtocolRefusal::fault("an-over-index-is-in-its-domain"))?;
        Ok(StorageBox::admitted(value, ctx.bounds(), ctx.builder())?)
    }

    /// FO-3: for each initial model state, instance 0 with its root thread
    /// settled from the start of `run`; under `activation on each`, no
    /// instance (ADR-027 AE-1).
    #[implements("FR-126-AC-26")]
    #[implements("FR-941-AC-16")]
    fn initial_state(
        &self,
        model: &ModelSimState,
        over: &StorageBox<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ProtocolState<M>, ProtocolRefusal> {
        #[cfg(feature = "test-support")]
        let _ = self.constructed_initial.try_update(
            std::sync::atomic::Ordering::Relaxed,
            std::sync::atomic::Ordering::Relaxed,
            |count| Some(count.saturating_add(1)),
        );
        let (instances, initial_findings) = if self.program.activation.is_some() {
            (BTreeMap::new(), Vec::new())
        } else {
            let started = self
                .start(0, None, model, over, ctx)
                .map_err(|error| match error {
                    settle::SettleError::Refused(refusal) => refusal,
                    settle::SettleError::Stopped(failure) => ProtocolRefusal::from(failure),
                })?;
            match started {
                roles::Started::Instance(instance) => {
                    (BTreeMap::from([(0, *instance)]), Vec::new())
                }
                roles::Started::Undecided { instance, finding } => {
                    // A proof failure is a reachable decision even when
                    // the guard cannot choose the next control.
                    let instances = if instance.loop_proof_violation.is_some() {
                        BTreeMap::from([(0, *instance)])
                    } else {
                        BTreeMap::new()
                    };
                    (instances, vec![*finding])
                }
            }
        };
        Ok(ProtocolState {
            model: model.clone(),
            instances,
            memory: self.memory.initial(),
            over: over.clone(),
            initial_findings,
            c4_visit: None,
        })
    }

    /// Select the immutable canonical identity allowance of this owned operation.
    #[must_use]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn with_identity_limits(mut self, identity: IdentityLimits) -> Self {
        self.model = self.model.with_identity_limits(identity);
        self
    }

    /// The operation's canonical identity allowance.
    pub fn identity_limits(&self) -> IdentityLimits {
        self.model.identity_limits()
    }

    /// The subject's admitted model system.
    pub fn model(&self) -> &ModelSystem<'a> {
        &self.model
    }

    /// The reference already admitted for this subject's `over` binder.
    /// Finite scalar inputs have no reference-valued subject metadata.
    /// This does not construct another model or re-enumerate its populations.
    #[implements("FR-125-AC-9")]
    pub fn selected_over_reference(&self) -> Option<ObjectReference> {
        match self.over_values.stored_single()? {
            Value::Reference(reference) => Some(reference.clone()),
            _ => None,
        }
    }

    /// The checked protocol clause.
    pub fn protocol(&self) -> &'a CheckedProtocol {
        self.protocol
            .expect("the source protocol accessor is used on a source route")
    }

    /// The selected declaration's name on either native execution route.
    #[implements("FR-630-AC-13")]
    pub fn protocol_name(&self) -> &str {
        &self.protocol_name
    }

    /// Declared binder names for a concrete protocol transition.
    #[implements("FR-630-AC-13")]
    pub fn transition_binder_names(&self, transition: &ProtocolTransition) -> Option<Vec<String>> {
        let path = transition.node()?;
        if let Some(protocol) = self.protocol {
            let control = protocol
                .controls()
                .controls()
                .iter()
                .find(|control| control.path().join("/") == path)?;
            return Some(
                protocol
                    .slots()
                    .scopes()
                    .binders()
                    .iter()
                    .filter(|binder| binder.node() == Some(control.node()))
                    .map(|binder| binder.name().to_owned())
                    .collect(),
            );
        }
        let program = self.package_program.as_ref()?;
        let binder = program
            .controls
            .values()
            .find(|control| control.path.join("/") == path)
            .and_then(|control| control.binder.as_ref())
            .or_else(|| (transition.kind() == StepKind::Finish).then_some(&program.finish_binder));
        let Some(binder) = binder else {
            return Some(Vec::new());
        };
        let name = self
            .model
            .input()
            .admitted_package()?
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| node.node_id == *binder)?
            .declaration
            .as_ref()?
            .qualified_name
            .last()?;
        Some(vec![name.to_string()])
    }

    /// Binder value types in declaration order for a unique protocol node path.
    #[implements("FR-630-AC-13")]
    pub fn protocol_node_binder_types(&self, node: &str) -> Vec<&ValueType> {
        let matches = |path: &[String]| {
            if node.contains('/') {
                path.join("/") == node
            } else {
                path.last().is_some_and(|last| last == node)
            }
        };
        if let Some(protocol) = self.protocol {
            let mut controls = protocol
                .controls()
                .controls()
                .iter()
                .filter(|control| matches(control.path()));
            let (Some(control), None) = (controls.next(), controls.next()) else {
                return Vec::new();
            };
            return protocol
                .slots()
                .scopes()
                .binders()
                .iter()
                .filter(|binder| binder.node() == Some(control.node()))
                .map(|binder| binder.value_type())
                .collect();
        }
        let Some(program) = self.package_program.as_ref() else {
            return Vec::new();
        };
        let mut controls = program
            .controls
            .values()
            .filter(|control| matches(&control.path));
        match (controls.next(), controls.next()) {
            (Some(control), None) => control.binder_type.as_deref().into_iter().collect(),
            (None, None)
                if program
                    .form
                    .finish
                    .node
                    .declaration
                    .as_ref()
                    .and_then(|declaration| declaration.qualified_name.last())
                    .is_some_and(|name| node.rsplit('/').next() == Some(name.as_ref())) =>
            {
                vec![&program.finish_binder_type]
            }
            _ => Vec::new(),
        }
    }

    /// FR-212 (ADR-027 PA-3, FSpec FR-430): the fairness set of an
    /// infinite-trace clause whose authored constraints are `authored`
    /// over this subject: the authored members, unless the protocol
    /// declares `scheduling adversarial` its scheduler constraints, and the
    /// `memory` constraints of its memory model (FR-228), in ascending JCS
    /// bytes.
    ///
    /// # Errors
    ///
    /// [`ProtocolFairnessError`] when an authored constraint names an
    /// operation the subject's model does not apply.
    pub fn fairness_set(
        &self,
        authored: &[filament_semantic_value::fairness::FairnessConstraint],
    ) -> Result<Vec<ProtocolFairness>, ProtocolFairnessError> {
        self.fairness_set_with_targets(authored, &[])
    }

    /// The FR-212 fairness set including checked protocol-node targets.
    pub fn fairness_set_with_targets(
        &self,
        authored: &[filament_semantic_value::fairness::FairnessConstraint],
        authored_targets: &[filament_checked::model::protocol::CheckedProtocolFairness],
    ) -> Result<Vec<ProtocolFairness>, ProtocolFairnessError> {
        let Some(protocol) = self.protocol else {
            return self.package_fairness_set(authored, authored_targets);
        };
        let memory = self
            .memory
            .fairness(&fairness::memory_branches(protocol, &self.governing));
        fairness::fairness_set(
            protocol,
            authored,
            authored_targets,
            |constraint| {
                let operation = constraint.operation();
                self.model
                    .operation_text(operation.declaring_type(), operation.name())
            },
            memory,
        )
    }

    /// Build the same fairness set from the admitted package protocol form.
    /// Package controls use checked-package node identities, so source
    /// `ProtocolNodeId` targets cannot be resolved against them directly.
    #[implements("FR-212-AC-3", "FR-940-AC-74")]
    fn package_fairness_set(
        &self,
        authored: &[filament_semantic_value::fairness::FairnessConstraint],
        authored_targets: &[filament_checked::model::protocol::CheckedProtocolFairness],
    ) -> Result<Vec<ProtocolFairness>, ProtocolFairnessError> {
        let Some(package) = self.package_program.as_ref() else {
            return Err(ProtocolFairnessError::UnknownProtocolTarget {
                name: self.protocol_name.clone(),
            });
        };
        let mut members = Vec::new();
        for constraint in authored_targets {
            if constraint.protocol() != package.name {
                return Err(ProtocolFairnessError::UnknownProtocolTarget {
                    name: constraint.protocol().to_owned(),
                });
            }
            let unknown_target = || ProtocolFairnessError::UnknownProtocolTarget {
                name: constraint.protocol().to_owned(),
            };
            let target = match constraint.target() {
                filament_checked::model::protocol::CheckedProtocolTarget::Root => {
                    ProtocolTarget::Root
                }
                filament_checked::model::protocol::CheckedProtocolTarget::AttemptNode { node } => {
                    let id = filament_checked::model::protocol::ProtocolNodeId::new(node.index());
                    let control = package
                        .controls
                        .get(&id)
                        .filter(|control| {
                            control.operation
                                == fsl_package_read::protocol_view::ControlOperation::Attempt
                        })
                        .ok_or_else(unknown_target)?;
                    ProtocolTarget::AttemptNode {
                        node: control.path.join("/"),
                    }
                }
                filament_checked::model::protocol::CheckedProtocolTarget::Branch {
                    parallel,
                    branch,
                } => {
                    let id = filament_checked::model::protocol::ProtocolNodeId::new(parallel.index());
                    let control = package
                        .controls
                        .get(&id)
                        .filter(|control| {
                            control.operation
                                == fsl_package_read::protocol_view::ControlOperation::Parallel
                                && control.branches.iter().any(|(name, _)| name == branch)
                        })
                        .ok_or_else(unknown_target)?;
                    ProtocolTarget::branch(control.path.join("/"), branch.clone())
                }
                filament_checked::model::protocol::CheckedProtocolTarget::CompensationTemplate {
                    index,
                } => {
                    let template = package.templates.get(*index).ok_or_else(unknown_target)?;
                    ProtocolTarget::CompensationTemplate {
                        template: template.name.clone(),
                    }
                }
            };
            members.push(ProtocolFairness::new(
                constraint.kind(),
                target,
                constraint.granularity(),
                FairnessOrigin::Authored,
            ));
        }
        for constraint in authored {
            let operation = constraint.operation();
            let name = self
                .model
                .operation_text(operation.declaring_type(), operation.name())
                .ok_or_else(|| ProtocolFairnessError::UnknownOperation {
                    name: operation.name().to_owned(),
                })?;
            members.push(ProtocolFairness::new(
                constraint.kind(),
                ProtocolTarget::Operation {
                    name: name.to_owned(),
                },
                constraint.granularity(),
                FairnessOrigin::Authored,
            ));
        }
        for target in authored_targets {
            if target.protocol() != package.name {
                return Err(ProtocolFairnessError::UnknownProtocolTarget {
                    name: target.protocol().to_owned(),
                });
            }
            let target_kind = match target.target() {
                filament_checked::model::protocol::CheckedProtocolTarget::Root => {
                    ProtocolTarget::Root
                }
                filament_checked::model::protocol::CheckedProtocolTarget::AttemptNode { node } => {
                    let package_node =
                        filament_checked::model::protocol::ProtocolNodeId::new(node.index());
                    let control = package.controls.get(&package_node).filter(|control| {
                        control.operation
                            == fsl_package_read::protocol_view::ControlOperation::Attempt
                    });
                    let Some(control) = control else {
                        return Err(ProtocolFairnessError::UnknownProtocolTarget {
                            name: target.protocol().to_owned(),
                        });
                    };
                    ProtocolTarget::AttemptNode {
                        node: control.path.join("/"),
                    }
                }
                filament_checked::model::protocol::CheckedProtocolTarget::Branch {
                    parallel,
                    branch,
                } => {
                    let package_node =
                        filament_checked::model::protocol::ProtocolNodeId::new(parallel.index());
                    let control = package.controls.get(&package_node).filter(|control| {
                        control.operation
                            == fsl_package_read::protocol_view::ControlOperation::Parallel
                            && control
                                .branches
                                .iter()
                                .any(|(label, _)| label == branch)
                    });
                    let Some(control) = control else {
                        return Err(ProtocolFairnessError::UnknownProtocolTarget {
                            name: target.protocol().to_owned(),
                        });
                    };
                    ProtocolTarget::branch(control.path.join("/"), branch.clone())
                }
                filament_checked::model::protocol::CheckedProtocolTarget::CompensationTemplate {
                    index,
                } => {
                    let Some(template) = package.templates.get(*index) else {
                        return Err(ProtocolFairnessError::UnknownProtocolTarget {
                            name: target.protocol().to_owned(),
                        });
                    };
                    ProtocolTarget::CompensationTemplate {
                        template: template.name.clone(),
                    }
                }
            };
            members.push(ProtocolFairness::new(
                target.kind(),
                target_kind,
                target.granularity(),
                FairnessOrigin::Authored,
            ));
        }

        if package.form.protocol.scheduling()
            != Some(fsl_package_read::protocol_view::Scheduling::Adversarial)
        {
            members.push(ProtocolFairness::scheduler(ProtocolTarget::Root));
            for control in package.controls.values().filter(|control| {
                control.operation == fsl_package_read::protocol_view::ControlOperation::Parallel
            }) {
                let parallel = control.path.join("/");
                for (branch, _) in &control.branches {
                    members.push(ProtocolFairness::scheduler(ProtocolTarget::branch(
                        parallel.clone(),
                        branch.clone(),
                    )));
                }
            }
            for template in &package.templates {
                members.push(ProtocolFairness::scheduler(
                    ProtocolTarget::CompensationTemplate {
                        template: template.name.clone(),
                    },
                ));
            }
        }

        let branches = self
            .governing
            .iter()
            .filter_map(|(parallel, model)| {
                let control = package.controls.get(parallel)?;
                Some(
                    control
                        .branches
                        .iter()
                        .map(move |(branch, _)| MemoryBranch {
                            model: *model,
                            parallel: control.path.join("/"),
                            branch: branch.clone(),
                        }),
                )
            })
            .flatten()
            .collect::<Vec<_>>();
        members.extend(self.memory.fairness(&branches));

        let mut keyed = BTreeMap::new();
        for member in members {
            let bytes =
                filament_canonical::to_vec(&member, filament_canonical::Limits::new(u64::MAX))
                    .map_err(|error| ProtocolFairnessError::Encoding(error.to_string()))?;
            keyed.entry(bytes).or_insert(member);
        }
        Ok(keyed.into_values().collect())
    }

    /// The memory model it runs under.
    pub fn memory(&self) -> &M {
        &self.memory
    }

    /// Initial contracted applications, retained for fixture inspection.
    #[cfg(feature = "test-support")]
    pub fn weak_accesses(&self) -> &WeakAccesses {
        &self.initial_contracted
    }

    /// Inspect the runtime classification without collapsing observations of
    /// a declaration by distinct protocol instances or thread paths.
    #[cfg(feature = "test-support")]
    #[implements("FR-220-AC-11")]
    pub fn enabled_accesses_at(
        &self,
        state: &ProtocolState<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<EnabledObservations, ExpansionFailure> {
        let accesses = self.state_accesses(state, &mut self.model.budget(), ctx)?;
        let observations = accesses
            .attempts
            .into_iter()
            .map(|(key, attempt)| (key.instance, key.path, attempt))
            .collect();
        Ok((accesses.shared, observations))
    }

    /// Whether `state` has an enabled non-atomic access to a shared location
    /// under EN-1's state-specific classification (FR-220, FR-224).
    ///
    /// Potential footprints do not count. The query applies each attempt at
    /// the model observations of this protocol state and considers only an
    /// enabled load or store without an ordering whose location is shared.
    ///
    /// # Errors
    ///
    /// [`ExpansionFailure`] when the state-specific application classification
    /// cannot complete within its evaluation budget.
    pub fn has_non_atomic_access_at(
        &self,
        state: &ProtocolState<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        let mut budget = self.model.budget();
        self.state_accesses(state, &mut budget, ctx)
            .map(|accesses| accesses.has_non_atomic_access())
    }

    /// The live threads of `state`, by instance and path.
    ///
    /// # Errors
    ///
    /// [`ProtocolRefusal::Fault`] when a thread rests at a node the protocol
    /// does not name.
    pub fn threads(&self, state: &ProtocolState<M>) -> Result<Vec<ThreadView>, ProtocolRefusal> {
        let mut views = Vec::new();
        for instance in state.instances.values() {
            for (path, thread) in &instance.threads {
                views.push(ThreadView {
                    path: path.clone(),
                    rest_point: self.rest_point(thread.rest)?,
                    disposition: thread.disposition,
                });
            }
        }
        Ok(views)
    }

    /// The binder environments of `state` (ADR-027 PS-5): each entry's
    /// binder node and the thread whose environment holds it.
    ///
    /// # Errors
    ///
    /// [`ProtocolRefusal::Fault`] when a binder's node is not one the
    /// protocol names.
    pub fn binders(
        &self,
        state: &ProtocolState<M>,
    ) -> Result<Vec<(String, ThreadPath)>, ProtocolRefusal> {
        let mut binders = Vec::new();
        for (thread, environment) in state
            .instances
            .values()
            .flat_map(|instance| &instance.environments)
        {
            for node in environment.keys() {
                binders.push((self.program.text(*node)?.to_owned(), thread.clone()));
            }
        }
        Ok(binders)
    }

    /// The protocol captures of each instance live at `state` (ADR-027
    /// ST-13), ascending by ordinal: the instance's ordinal and the RFC 8785
    /// bytes of each capture's name and FR-181 typed value, the values every
    /// role of the instance holds (FR-218). A capture is evaluated once when
    /// its instance starts and is gone once the instance finishes, so a
    /// reader binds each instance's bytes when it first sees the instance.
    /// Empty when the protocol declares no capture.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when an instance holds a different number of
    /// captures than the protocol declares, or a capture value has no typed
    /// canonical representation.
    pub fn capture_bytes(
        &self,
        state: &ProtocolState<M>,
    ) -> Result<Vec<(u64, Vec<u8>)>, ExpansionFailure> {
        if self.program.captures.is_empty() {
            return Ok(Vec::new());
        }
        state
            .instances
            .iter()
            .map(|(ordinal, instance)| {
                if instance.captures.len() != self.program.captures.len() {
                    return Err(broken());
                }
                let captures = self
                    .program
                    .captures
                    .iter()
                    .zip(&instance.captures)
                    .map(|(capture, bound)| (Enc::text(capture.name.clone()), bound.enc.clone()))
                    .collect();
                filament_canonical::to_vec(
                    &map_enc(captures),
                    filament_canonical::Limits::new(u64::MAX),
                )
                .map(|bytes| (*ordinal, bytes))
                .map_err(|_| broken())
            })
            .collect()
    }

    /// FSpec FR-425's `<rest>` of `rest`.
    fn rest_point(&self, rest: Rest) -> Result<RestPoint, ProtocolRefusal> {
        let (kind, node) = self.borrowed_rest(rest)?;
        Ok(RestPoint {
            kind,
            node: node.map(str::to_owned),
        })
    }

    /// The canonical key of the registration `key` (FSpec FR-425).
    fn registration_key(&self, key: &Registered) -> Result<RegistrationKey, ProtocolRefusal> {
        Ok(RegistrationKey {
            template: self.program.template(key.template)?.name.clone(),
            thread: key.thread.clone(),
            ordinal: key.ordinal,
        })
    }

    /// ADR-027 PS-8: the key members of `state`, the memory component
    /// apart. A template's commit node that a step has occurred at is a
    /// `control` entry `{"type":"commit","instance","node"}`, with value
    /// `{"type":"commit-state","occurred":true}`: CP-1 and CP-4 read it, and
    /// PS-8 lists no member for it. A compensation thread's `thread-state`
    /// also names the registration it compensates, as `registration`: which
    /// registration each thread's `cattempt` and `cend` act on decides its
    /// successors, and PS-8 lists no member for that mapping either. A
    /// compensation thread's attempt record is an `observations` entry
    /// `{"type":"attempt-record","thread"}`.
    #[implements("FR-205-AC-9")]
    fn key_members(&self, state: &ProtocolState<M>, quotient: bool) -> Vec<(&'static str, Enc)> {
        let members = match self.borrowed_key_members(state, quotient, &LegacyKeyParts) {
            Ok(members) => members,
            Err(never) => match never {},
        };
        members
            .into_iter()
            .map(|(name, part)| (name, part.retained(self, state)))
            .collect()
    }

    /// The value of each binder slot the node `reader` of the thread `path`
    /// reads: slot 0, the `over` input; a binder of a node, the entry of
    /// `path`'s own environment (ADR-027 PS-5). A slot `reader` does not
    /// read is `None`.
    fn frame(
        &self,
        instance: &Instance,
        path: &ThreadPath,
        reader: filament_checked::model::protocol::ProtocolNodeId,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<Option<Value>>, Stop> {
        let mut frame = Vec::with_capacity(self.program.slots.len());
        for (slot, node) in self.program.slots.iter().enumerate() {
            let value = match node {
                None if slot == 0 => Some(&instance.over),
                None if Some(slot) == self.program.activation_slot => instance
                    .trigger
                    .as_ref()
                    .filter(|_| self.program.reads(slot, reader))
                    .and_then(|bound| bound.value.as_ref()),
                None => self
                    .program
                    .capture_of(slot)
                    .and_then(|capture| instance.captures.get(capture))
                    .filter(|_| self.program.reads(slot, reader))
                    .and_then(|bound| bound.value.as_ref()),
                Some(_) if !self.program.reads(slot, reader) => None,
                Some(node) => instance
                    .entry(*node, path)
                    .and_then(|bound| bound.value.as_ref()),
            };
            frame.push(frame_value(value, ctx)?);
        }
        Ok(frame)
    }

    /// One slot body at the observation `observed`, over `frame`.
    fn evaluate(
        &self,
        body: &filament_checked::CheckedBody,
        frame: Vec<Option<Value>>,
        observed: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseEvaluationVerdict, ExpansionFailure> {
        let observation = self.model.observation_of(observed, ctx)?;
        self.evaluate_in(body, frame, &observation, ctx)
    }

    /// Evaluate a checked loop-proof expression without coercing a scalar
    /// variant to a Boolean verdict.
    #[deny(clippy::wildcard_enum_match_arm)]
    #[implements("FR-063-AC-7")]
    #[implements("FR-226-AC-13")]
    #[implements("FR-090-AC-27")]
    #[implements("FR-941-AC-16")]
    fn evaluate_loop_value(
        &self,
        body: &filament_checked::CheckedBody,
        frame: Vec<Option<Value>>,
        observed: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Value, ProtocolLoopProofFailure>, ExpansionFailure> {
        let observation = self.model.observation_of(observed, ctx)?;
        let evaluation = self
            .evaluator
            .evaluate_protocol_slot(body, frame, &observation.environment, &mut *ctx)
            .map_err(|_| broken())?;
        self.model.check_replay_evaluation(&evaluation.outcome)?;
        loop_value_outcome(evaluation.outcome, ctx)
    }

    /// Read a checker-owned admitted proof with the live binder frame and
    /// original observation provenance, through the shared value evaluator.
    #[implements("FR-1048-AC-4")]
    #[implements("FR-090-AC-27")]
    #[implements("FR-941-AC-16")]
    fn evaluate_package_loop_value(
        &self,
        proof: &fsl_package_read::BareProtocolProof,
        frame: Vec<Option<Value>>,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Value, ProtocolLoopProofFailure>, ExpansionFailure> {
        let package = self.package_program.as_ref().ok_or_else(broken)?;
        let observation = self.package_observation(state, ctx)?;
        let required: BTreeSet<_> = proof
            .sources()
            .iter()
            .map(|source| source.binder().to_owned())
            .collect();
        let frame = self
            .program
            .package_binders
            .iter()
            .zip(frame)
            .filter_map(|(binder, value)| binder.as_ref().map(|binder| (binder, value)));
        let binders = self.package_binders_for_reads(frame, &observation, &required, ctx)?;
        let supply = package
            .supply(binders, Some(&observation), ctx)
            .map_err(program_stop)?;
        let evaluated = self
            .evaluator
            .evaluate_package_protocol_proof(proof, &supply, &mut *ctx)
            .map_err(|_| broken())?;
        let crate::value::ProtocolSlotEvaluation::Evaluated(evaluation) = evaluated else {
            return Err(broken());
        };
        self.model.check_replay_evaluation(&evaluation.outcome)?;
        loop_value_outcome(evaluation.outcome, ctx)
    }

    /// Evaluate an ordinary stage expression using its admitted binder identities.
    #[implements("FR-1048-AC-3", "FR-1048-AC-5")]
    #[implements("FR-941-AC-16")]
    fn evaluate_expression(
        &self,
        expression: &program::Expression<'_>,
        frame: Vec<Option<Value>>,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<filament_eval::Evaluation, ExpansionFailure> {
        let evaluation = match expression {
            program::Expression::Source(body) => {
                let observation = self.model.observation_of(state, ctx)?;
                self.evaluator
                    .evaluate_protocol_slot(body, frame, &observation.environment, &mut *ctx)
                    .map_err(|_| broken())
            }
            program::Expression::Package { slot, binders, .. } => {
                let package = self.package_program.as_ref().ok_or_else(broken)?;
                let observation = self.package_observation(state, ctx)?;
                let values = self.package_supplied_binders(
                    binders.iter().zip(frame),
                    &observation,
                    slot,
                    ctx,
                )?;
                let supply = package
                    .supply_for_slot(slot, values, Some(&observation), ctx)
                    .map_err(program_stop)?;
                match package
                    .evaluate_slot(slot, &supply, &mut *ctx)
                    .map_err(|_| broken())?
                {
                    crate::value::ProtocolSlotEvaluation::Evaluated(evaluation) => Ok(evaluation),
                    crate::value::ProtocolSlotEvaluation::Unavailable { .. } => Err(broken()),
                }
            }
        }?;
        self.model.check_replay_evaluation(&evaluation.outcome)?;
        Ok(evaluation)
    }

    /// [`Self::evaluate`] over a thread's observation, whose synthesized
    /// observation is built once however many bodies read it.
    fn evaluate_observed(
        &self,
        body: &filament_checked::CheckedBody,
        frame: Vec<Option<Value>>,
        observed: &Observed<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseEvaluationVerdict, ExpansionFailure> {
        let observation = self.model.observation_at(observed, ctx)?;
        self.evaluate_in(body, frame, observation, ctx)
    }

    /// `body` with `frame`, read over `observation`.
    #[implements("FR-226-AC-13")]
    #[implements("FR-941-AC-16")]
    fn evaluate_in(
        &self,
        body: &filament_checked::CheckedBody,
        frame: Vec<Option<Value>>,
        observation: &Observation,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseEvaluationVerdict, ExpansionFailure> {
        let evaluation = self
            .evaluator
            .evaluate_protocol_slot(body, frame, &observation.environment, &mut *ctx)
            .map_err(|_| broken())?;
        evaluation_verdict(&self.model, evaluation)
    }

    /// Evaluate a protocol expression that yields a value rather than a
    /// Boolean predicate (FR-390, FR-731).
    #[implements("FR-226-AC-13")]
    #[implements("FR-941-AC-16")]
    fn evaluate_value_in(
        &self,
        body: &filament_checked::CheckedBody,
        frame: Vec<Option<Value>>,
        observation: &Observation,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Value, ClauseOutcome>, ExpansionFailure> {
        let evaluation = self
            .evaluator
            .evaluate_protocol_slot(body, frame, &observation.environment, &mut *ctx)
            .map_err(|_| broken())?;
        self.model.check_replay_evaluation(&evaluation.outcome)?;
        value_outcome(evaluation)
    }

    /// Evaluate an admitted native value slot with precisely its required binders.
    #[implements("FR-226-AC-13")]
    #[implements("FR-941-AC-16")]
    fn evaluate_package_value(
        &self,
        slot: &crate::value::ProtocolSlot,
        frame: Vec<Option<Value>>,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Value, ClauseOutcome>, ExpansionFailure> {
        let package = self.package_program.as_ref().ok_or_else(broken)?;
        let observation = self.package_observation(state, ctx)?;
        let binders = self.package_binder_values(frame, &observation, slot, ctx)?;
        let supply = package
            .supply_for_slot(slot, binders, Some(&observation), ctx)
            .map_err(program_stop)?;
        let result = package
            .evaluate_slot(slot, &supply, &mut *ctx)
            .map_err(|_| broken())?;
        match result {
            crate::value::ProtocolSlotEvaluation::Evaluated(evaluation) => {
                self.model.check_replay_evaluation(&evaluation.outcome)?;
                value_outcome(evaluation)
            }
            crate::value::ProtocolSlotEvaluation::Unavailable { .. } => Err(broken()),
        }
    }

    /// Evaluate both ends against the candidate frame and observed model state.
    fn related_values(
        &self,
        ends: &program::RelatedEnds<'_>,
        frame: Vec<Option<Value>>,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<[Result<Value, ClauseOutcome>; 2], ExpansionFailure> {
        match ends {
            program::RelatedEnds::Source(ends) => {
                let observation = self.model.observation_of(state, ctx)?;
                Ok([
                    self.evaluate_value_in(ends[0], copy_frame(&frame, ctx)?, &observation, ctx)?,
                    self.evaluate_value_in(ends[1], frame, &observation, ctx)?,
                ])
            }
            program::RelatedEnds::Package(ends) => Ok([
                self.evaluate_package_value(&ends[0], copy_frame(&frame, ctx)?, state, ctx)?,
                self.evaluate_package_value(&ends[1], frame, state, ctx)?,
            ]),
        }
    }

    /// Evaluate a package control constraint from admitted binder identities.
    /// A package expression receives the state values by node identity and
    /// never crosses through a synthetic `CheckedBody`.
    pub(super) fn evaluate_package_control(
        &self,
        node: filament_checked::model::protocol::ProtocolNodeId,
        frame: Vec<Option<Value>>,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<ClauseEvaluationVerdict>, ExpansionFailure> {
        let Some(package) = self.package_program.as_ref() else {
            return Ok(None);
        };
        let Some(control) = package.controls.get(&node) else {
            return Ok(None);
        };
        let Some(slot) = control.constraint.as_ref() else {
            return Ok(None);
        };
        self.evaluate_package_slot(slot, frame, state, ctx)
            .map(Some)
    }

    /// Evaluate an admitted package predicate, including a choice case guard.
    #[implements("FR-226-AC-13")]
    #[implements("FR-941-AC-16")]
    pub(super) fn evaluate_package_slot(
        &self,
        slot: &crate::value::ProtocolSlot,
        frame: Vec<Option<Value>>,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseEvaluationVerdict, ExpansionFailure> {
        let package = self.package_program.as_ref().ok_or_else(broken)?;
        let observation = self.package_observation(state, ctx)?;
        let binders = self.package_binder_values(frame, &observation, slot, ctx)?;
        let supply = package
            .supply_for_slot(slot, binders, Some(&observation), ctx)
            .map_err(program_stop)?;
        let result = package
            .evaluate_slot(slot, &supply, &mut *ctx)
            .map_err(|_| broken())?;
        package_slot_verdict(&self.model, Some(result))
    }

    /// Evaluate the package finish constraint over its finish record.
    #[implements("FR-226-AC-13")]
    #[implements("FR-941-AC-16")]
    pub(super) fn evaluate_package_finish(
        &self,
        frame: Vec<Option<Value>>,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<ClauseEvaluationVerdict>, ExpansionFailure> {
        let Some(package) = self.package_program.as_ref() else {
            return Ok(None);
        };
        let Some(slot) = package.finish.as_ref() else {
            return Ok(None);
        };
        let observation = self.package_observation(state, ctx)?;
        let binders = self.package_binder_values(frame, &observation, slot, ctx)?;
        let supply = package
            .supply_for_slot(slot, binders, Some(&observation), ctx)
            .map_err(program_stop)?;
        let result = package
            .evaluate_finish(&supply, &mut *ctx)
            .map_err(|_| broken())?;
        result
            .map(|evaluation| package_slot_verdict(&self.model, Some(evaluation)))
            .transpose()
    }

    #[implements("FR-882-AC-3")]
    #[implements("FR-226-AC-9", "FR-533-AC-5", "FR-533-AC-6")]
    fn package_observation(
        &self,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<
        filament_semantic_value::admission::ObservationAdmission<
            fsl_package_read::evaluation_view::AdmittedProtocolObservation<'static>,
        >,
        ExpansionFailure,
    > {
        let subject = self.package_subject.ok_or_else(broken)?;
        let request = &subject.model.simulation;
        let package = self.package_program.as_ref().ok_or_else(broken)?;
        // A reference `over` selects the model that declares its object type
        // (FR-125); a scalar `over` has no declaring model, so the subject's
        // single model selection supplies the observation (FR-882-AC-3).
        let selection = match &package.over_type {
            ValueType::Reference(over) => {
                let declaring = self
                    .model
                    .declaring_package(over.clone())
                    .ok_or_else(broken)?;
                request
                    .input
                    .model_selections
                    .iter()
                    .find(|selection| selection.identity == declaring)
            }
            _ => {
                let mut all = request.input.model_selections.iter();
                match (all.next(), all.next()) {
                    (Some(only), None) => Some(only),
                    _ => None,
                }
            }
        }
        .ok_or_else(broken)?;
        self.model
            .package_protocol_observation(selection, state, ctx)
    }

    fn package_binder_values(
        &self,
        frame: Vec<Option<Value>>,
        observation: &filament_semantic_value::admission::ObservationAdmission<
            fsl_package_read::evaluation_view::AdmittedProtocolObservation<'_>,
        >,
        slot: &crate::value::ProtocolSlot,
        ctx: &EvalContext<'_>,
    ) -> Result<
        Vec<(
            filament_contract_model::CheckedNodeId,
            crate::value::ProtocolSuppliedValue,
        )>,
        ExpansionFailure,
    > {
        let binders = self
            .program
            .package_binders
            .iter()
            .zip(frame)
            .filter_map(|(binder, value)| binder.as_ref().map(|binder| (binder, value)));
        self.package_supplied_binders(binders, observation, slot, ctx)
    }

    /// Package live-frame and FIFO payload values without inferring their
    /// reference origins from population membership.
    #[implements(
        "FR-1048-AC-1",
        "FR-1048-AC-2",
        "FR-1048-AC-3",
        "FR-1048-AC-4",
        "FR-1048-AC-5",
        "FR-1048-AC-8"
    )]
    fn package_supplied_binders<'b>(
        &self,
        binders: impl IntoIterator<Item = (&'b filament_contract_model::CheckedNodeId, Option<Value>)>,
        observation: &filament_semantic_value::admission::ObservationAdmission<
            fsl_package_read::evaluation_view::AdmittedProtocolObservation<'_>,
        >,
        slot: &crate::value::ProtocolSlot,
        ctx: &EvalContext<'_>,
    ) -> Result<
        Vec<(
            filament_contract_model::CheckedNodeId,
            crate::value::ProtocolSuppliedValue,
        )>,
        ExpansionFailure,
    > {
        let package = self.package_program.as_ref().ok_or_else(broken)?;
        let required = package
            .slot_binders(slot, ctx)
            .map_err(program_stop)?
            .into_iter()
            .collect();
        self.package_binders_for_reads(binders, observation, &required, ctx)
    }

    /// Canonical parameter nodes can be shared by disjoint source scopes.
    /// The thread frame supplies the single live binding; absent sibling
    /// slots must not become duplicate caller supplies.
    #[implements(
        "FR-1048-AC-1",
        "FR-1048-AC-2",
        "FR-1048-AC-3",
        "FR-1048-AC-4",
        "FR-1048-AC-5",
        "FR-1048-AC-8"
    )]
    fn package_binders_for_reads<'b>(
        &self,
        binders: impl IntoIterator<Item = (&'b filament_contract_model::CheckedNodeId, Option<Value>)>,
        observation: &filament_semantic_value::admission::ObservationAdmission<
            fsl_package_read::evaluation_view::AdmittedProtocolObservation<'_>,
        >,
        required: &BTreeSet<NodeKey>,
        ctx: &EvalContext<'_>,
    ) -> Result<
        Vec<(
            filament_contract_model::CheckedNodeId,
            crate::value::ProtocolSuppliedValue,
        )>,
        ExpansionFailure,
    > {
        let filament_semantic_value::admission::ObservationAdmission::Admitted(_) = observation
        else {
            return Err(broken());
        };
        let subject = self.package_subject.ok_or_else(broken)?;
        let package = self.package_program.as_ref().ok_or_else(broken)?;
        let mut selected =
            BTreeMap::<NodeKey, (filament_contract_model::CheckedNodeId, Option<Value>)>::new();
        for (binder, value) in binders {
            let key = self
                .evaluator
                .package_node_key(binder, ctx.bounds(), ctx.builder())?
                .ok_or_else(broken)?;
            if !required.contains(&key) {
                continue;
            }
            match selected.entry(key) {
                std::collections::btree_map::Entry::Vacant(entry) => {
                    entry.insert((binder.clone(), value));
                }
                std::collections::btree_map::Entry::Occupied(mut entry) => {
                    if value.is_some() {
                        if entry.get().1.is_some() {
                            return Err(broken());
                        }
                        entry.insert((binder.clone(), value));
                    }
                }
            }
        }
        selected
            .into_values()
            .map(|(binder, value)| {
                let value =
                    package_binder_value(value, &binder, &package.over, &subject.over, ctx)?;
                Ok((binder, value))
            })
            .collect()
    }

    /// FR-211 and ADR-027 PD-1: the class of `state`. A state with no live
    /// instance is intended; otherwise the protocol's `terminal` member
    /// decides, read through the one clause evaluator.
    #[implements("FR-226-AC-13")]
    #[implements("FR-941-AC-16")]
    fn classify(
        &self,
        state: &ProtocolState<M>,
        expansion: &ProtocolExpansion<M>,
        cut: Cut,
        ctx: &mut EvalContext<'_>,
    ) -> Result<TerminalClass, ExpansionFailure> {
        let has_successor = !expansion.successors.is_empty();
        if self.program.activation.is_some() {
            // ADR-027 PB-4, PD-2, PD-5: under `on each`, a state at the
            // instance bound is never terminal; a state with a live instance
            // whose every enabled step is an `activate` is terminal, since no
            // instance can move until a trigger arrives.
            if cut.instances {
                return Ok(TerminalClass::NotTerminal);
            }
            let only_activations = expansion
                .successors
                .iter()
                .all(|(transition, _)| transition.kind() == StepKind::Activate);
            if has_successor && (state.instances.is_empty() || !only_activations) {
                return Ok(TerminalClass::NotTerminal);
            }
        } else if has_successor {
            return Ok(TerminalClass::NotTerminal);
        }
        if state.instances.is_empty() {
            return Ok(TerminalClass::Intended);
        }
        match &self.program.terminal {
            Terminal::None => Ok(TerminalClass::Deadlocked),
            Terminal::Any => Ok(TerminalClass::Intended),
            terminal @ (Terminal::SourceWhen(_) | Terminal::PackageWhen(_)) => {
                let mut frame: Vec<Option<Value>> = std::iter::repeat_with(|| None)
                    .take(self.program.slots.len())
                    .collect();
                if let Some(first) = frame.first_mut() {
                    *first = frame_value(Some(&state.over), ctx)?;
                }
                // Only `on origin` lets the predicate read the captures
                // (FR-381), and then the one instance is ordinal 0.
                if let Some(instance) = state.instances.get(&0) {
                    for (index, bound) in instance.captures.iter().enumerate() {
                        let slot = self.program.capture_slots.get(index).copied();
                        if let Some(entry) = slot.and_then(|slot| frame.get_mut(slot)) {
                            *entry = frame_value(bound.value.as_ref(), ctx)?;
                        }
                    }
                }
                let observed = self.memory.atom_values(&state.memory, &state.model);
                let verdict = match terminal {
                    Terminal::SourceWhen(predicate) => {
                        self.evaluate(predicate, frame, &observed, ctx)?
                    }
                    Terminal::PackageWhen(slot) => {
                        let package = self.package_program.as_ref().ok_or_else(broken)?;
                        let observation = self.package_observation(&observed, ctx)?;
                        let binders = self.package_binder_values(frame, &observation, slot, ctx)?;
                        let supply = package
                            .supply_for_slot(slot, binders, Some(&observation), ctx)
                            .map_err(program_stop)?;
                        let result = self
                            .evaluator
                            .evaluate_package_protocol_slot(slot, &supply, &mut *ctx)
                            .map_err(|_| broken())?;
                        package_slot_verdict(&self.model, Some(result))?
                    }
                    Terminal::None | Terminal::Any => return Err(broken()),
                };
                Ok(match verdict {
                    ClauseEvaluationVerdict::True => TerminalClass::Intended,
                    ClauseEvaluationVerdict::False => TerminalClass::Deadlocked,
                    ClauseEvaluationVerdict::Undecided(outcome) => {
                        if let Some(cause) = outcome.undefined_cause() {
                            TerminalClass::Undefined {
                                model: super::model::TerminalModel::named(
                                    self.protocol_name.clone(),
                                ),
                                cause,
                            }
                        } else if let ClauseOutcome::KernelStopped(stop) = outcome {
                            return Err(ExpansionFailure::Stopped(stop));
                        } else {
                            TerminalClass::Undecided {
                                model: super::model::TerminalModel::named(
                                    self.protocol_name.clone(),
                                ),
                            }
                        }
                    }
                })
            }
        }
    }
}

/// Preserve the same loop-proof outcome on the source and package routes.
#[deny(clippy::wildcard_enum_match_arm)]
#[implements("FR-063-AC-7", "FR-090-AC-27", "FR-1048-AC-4")]
fn loop_value_outcome(
    outcome: FamilyOutcome<Value>,
    ctx: &EvalContext<'_>,
) -> Result<Result<Value, ProtocolLoopProofFailure>, ExpansionFailure> {
    Ok(match outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => Ok(value),
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(_))))
        | FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(_)) => {
            Err(ProtocolLoopProofFailure::Undefined)
        }
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(_))))
        | FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_)) => {
            Err(ProtocolLoopProofFailure::EvaluationRefused)
        }
        FamilyOutcome::Evaluated(Outcome::Stopped(stop)) => return Err(stop.into()),
        FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)) => {
            let original = Box::new(crate::semantic_incomplete::snapshot(cause));
            let cause = fsl_foundation::semantic_incomplete::RetainedSemanticIncomplete::admit(
                original,
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(|(_, stop)| ExpansionFailure::from_stop(stop))?;
            Err(ProtocolLoopProofFailure::FamilyIncomplete(cause))
        }
        // FR-063: the probe arm is only in builds of downstream crates.
        #[cfg(seam_probe_eval_downstream)]
        FamilyOutcome::__SeamProbe => unreachable!("never constructed outside the probe build"),
    })
}

/// Preserve value and typed non-value outcomes for both expression routes.
#[deny(clippy::wildcard_enum_match_arm)]
#[implements("FR-063-AC-7")]
fn value_outcome(
    evaluation: filament_eval::Evaluation,
) -> Result<Result<Value, ClauseOutcome>, ExpansionFailure> {
    let location = evaluation.location;
    let result = match evaluation.outcome {
        filament_eval::FamilyOutcome::Evaluated(outcome) => match outcome {
            filament_exact::Outcome::Completed(value) => Ok(value),
            filament_exact::Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(cause))) => {
                Err(ClauseOutcome::KernelUndefined(cause))
            }
            filament_exact::Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(cause))) => {
                Err(ClauseOutcome::KernelRefused(cause))
            }
            filament_exact::Outcome::Stopped(stop) => {
                Err(ClauseOutcome::from_kernel_stop(stop, location.clone()))
            }
        },
        filament_eval::FamilyOutcome::FamilyEvaluated(family) => Err(match family {
            filament_eval::FamilyResult::Refused(cause) => {
                ClauseOutcome::family_refusal(cause.as_ref(), location.as_ref())
            }
            filament_eval::FamilyResult::Undefined(cause) => {
                ClauseOutcome::FamilyUndefined(cause.undefined_record().reason)
            }
            filament_eval::FamilyResult::Incomplete(cause) => {
                ClauseOutcome::from_incomplete_cause(cause)
            }
        }),
        // FR-063: a seam over `FamilyOutcome`, as above.
        #[cfg(seam_probe_eval_downstream)]
        filament_eval::FamilyOutcome::__SeamProbe => {
            unreachable!("never constructed outside the probe build")
        }
    };
    if let Err(outcome) = &result {
        if let Some(stop) = outcome.allocation_stop() {
            return Err(stop);
        }
    }
    Ok(result)
}

#[implements("FR-941-AC-16")]
fn package_slot_verdict(
    model: &ModelSystem<'_>,
    result: Option<crate::value::ProtocolSlotEvaluation>,
) -> Result<ClauseEvaluationVerdict, ExpansionFailure> {
    match result {
        None => Ok(ClauseEvaluationVerdict::True),
        Some(crate::value::ProtocolSlotEvaluation::Evaluated(evaluation)) => {
            evaluation_verdict(model, evaluation)
        }
        Some(crate::value::ProtocolSlotEvaluation::Unavailable { .. }) => Err(broken()),
    }
}

#[implements("FR-941-AC-16")]
fn evaluation_verdict(
    model: &ModelSystem<'_>,
    evaluation: filament_eval::Evaluation,
) -> Result<ClauseEvaluationVerdict, ExpansionFailure> {
    model.check_replay_evaluation(&evaluation.outcome)?;
    let verdict = verdict(evaluation.outcome, evaluation.location.as_ref());
    if let ClauseEvaluationVerdict::Undecided(outcome) = &verdict {
        if let Some(stop) = outcome.allocation_stop() {
            return Err(stop);
        }
    }
    Ok(verdict)
}

fn broken() -> ExpansionFailure {
    ExpansionFailure::fault(BROKEN)
}

/// A package program refusal encountered after construction is an invariant
/// fault unless it carries the canonical caller stop record.
fn program_stop(refusal: PackageProgramRefusal) -> ExpansionFailure {
    match refusal {
        PackageProgramRefusal::Stopped(record) => ExpansionFailure::Stopped(record),
        PackageProgramRefusal::Allocation { requested_bytes } => {
            ExpansionFailure::Allocation { requested_bytes }
        }
        PackageProgramRefusal::Fault(_) => broken(),
        PackageProgramRefusal::CatalogFault(code) => ExpansionFailure::Fault(code),
        _ => broken(),
    }
}

/// The refusal of reading the footprint of the package node `node` of
/// `package`: a stop the read carries stays a stop.
pub(super) fn node_read_refusal(
    package: &str,
    node: String,
    error: crate::simulation::model::ProtocolNodeReadError,
) -> ProtocolRefusal {
    use crate::simulation::model::ProtocolNodeReadError;
    use fsl_semantics::model::footprint::FootprintDerivationError;
    match error {
        ProtocolNodeReadError::Selection(failure) => {
            match package_program::selection_stop(&failure) {
                Some(stop) => stop.into(),
                None => ProtocolRefusal::PackageNodeFootprint {
                    package: package.to_owned(),
                    node,
                    failure,
                },
            }
        }
        ProtocolNodeReadError::Footprint(FootprintDerivationError::Stopped(stop)) => stop.into(),
        ProtocolNodeReadError::Footprint(FootprintDerivationError::Refused(refusal)) => {
            ProtocolRefusal::NodeFootprint { node, refusal }
        }
        ProtocolNodeReadError::Footprint(FootprintDerivationError::Allocation {
            requested_bytes,
        }) => ProtocolRefusal::Allocation { requested_bytes },
        ProtocolNodeReadError::Footprint(FootprintDerivationError::Fault(_)) => {
            ProtocolRefusal::fault("a-protocol-node-footprint-derives")
        }
        ProtocolNodeReadError::Fault(_) => {
            ProtocolRefusal::fault("a-protocol-node-read-fault-stays-a-fault")
        }
    }
}

/// The refusal of a model footprint derived for the node `node`: a stop stays
/// a stop, a form with no footprint rule is that node's refusal, and a
/// transition or constraint the model does not know breaks `invariant`.
pub(super) fn footprint_refusal(
    error: FootprintError,
    node: &str,
    invariant: &'static str,
) -> ProtocolRefusal {
    match error {
        FootprintError::Stopped(stop) => stop.into(),
        FootprintError::Refused(refusal) => ProtocolRefusal::NodeFootprint {
            node: node.to_owned(),
            refusal,
        },
        FootprintError::Allocation { requested_bytes } => {
            ProtocolRefusal::Allocation { requested_bytes }
        }
        FootprintError::Fault(_) => ProtocolRefusal::fault(invariant),
        FootprintError::UnknownTransition | FootprintError::UnknownConstraint => {
            ProtocolRefusal::fault(invariant)
        }
    }
}

/// A package program refusal met while stepping an admitted program: the
/// caller's stop stays the stop; any other refusal is a broken invariant.
impl<'a, M: MemoryModel> TransitionSystem for ProtocolSystem<'a, M> {
    type State = ProtocolState<M>;
    type TransitionId = ProtocolTransition;
    type Key = ProtocolKey<M::Component>;
    type Finding = ModelFinding;

    type InitialError = ProtocolRefusal;

    fn initial_iter(
        &self,
    ) -> impl crate::simulation::explore::InitialStream<Self::State, Self::InitialError> + '_ {
        RootStream {
            roots: self.model_roots(),
            build: move |root: Result<_, ExpansionFailure>, ctx: &mut EvalContext<'_>| {
                let (model, index): (Rc<ModelSimState>, u128) = root?;
                let over = self.over_at(index, ctx)?;
                self.initial_state(&model, &over, ctx)
            },
        }
    }

    /// The concrete key: every occurrence ordinal stays, so a reported or
    /// replayed post-state carries its occurrence keys (FR-205). A system the
    /// certificate checker builds with [`ProtocolSystem::with_visited_quotient`]
    /// drops the unread effect ordinals as the search's visited key does.
    fn key(&self, state: &Self::State) -> Self::Key {
        ProtocolKey {
            members: self.key_members(state, self.visited_quotient),
            memory: state.memory.clone(),
        }
    }

    #[implements("FR-205-AC-16")]
    fn visited_state_key(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<crate::simulation::StateKey, key::StateKeyError> {
        if self.message_reads.is_none() {
            return self.encoded_state_key(state, identity, ctx);
        }
        Ok(crate::simulation::key::canonical_state_key(
            &ProtocolKey {
                members: self.key_members(state, true),
                memory: state.memory.clone(),
            },
            identity,
        )?)
    }

    fn successors(
        &self,
        state: &Self::State,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionFailure> {
        let mut expansion = self.expand_bounded(state, ctx)?.0;
        self.canonical_successors(&mut expansion)?;
        Ok(expansion)
    }

    fn offered_reductions(&self) -> OfferedReductions {
        OfferedReductions {
            partial_order: true,
            ..OfferedReductions::NONE
        }
    }

    #[implements("FR-162-AC-6", "FR-162-AC-7", "FR-162-AC-8")]
    fn footprint(
        &self,
        transition: &Self::TransitionId,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<crate::simulation::footprint::Footprint, ExpansionFailure>> {
        Some(
            self.por_footprint(transition, ctx)
                .map_err(|original| match original {
                    ProtocolFootprintError::Expansion(stop) => stop,
                    ProtocolFootprintError::Model(_)
                    | ProtocolFootprintError::PackageExpression(_)
                    | ProtocolFootprintError::Refused(_)
                    | ProtocolFootprintError::UnknownStep => ExpansionFailure::fault(BROKEN),
                }),
        )
    }
}

impl<M: MemoryModel> SubjectSystem for ProtocolSystem<'_, M> {
    #[cfg(feature = "test-support")]
    #[implements("FR-126-AC-26")]
    fn generated_model_initial_states(&self) -> u64 {
        self.model.generated_initial_count()
    }

    #[cfg(feature = "test-support")]
    #[implements("FR-126-AC-26")]
    fn constructed_protocol_initial_states(&self) -> u64 {
        self.constructed_initial_count()
    }

    fn initial_for_check(
        &self,
        max_states: usize,
    ) -> impl crate::simulation::explore::InitialStream<Self::State, InitialStateRefusal> + '_ {
        self.initial_for_check_using_identity(max_states, identity_limits())
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7", "FR-126-AC-26")]
    fn initial_for_check_with_identity<'a>(
        &'a self,
        max_states: usize,
        _symmetry: &'a crate::simulation::SymmetryGroup,
        identity: IdentityLimits,
    ) -> impl crate::simulation::explore::InitialStream<Self::State, InitialStateRefusal> + 'a {
        self.initial_for_check_using_identity(max_states, identity)
    }

    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-259-AC-6", "FR-259-AC-7")]
    fn bounded_initials<'a, P: 'a>(
        &'a self,
        max_states: usize,
        _group: &'a crate::simulation::SymmetryGroup,
        identity: IdentityLimits,
        observed_distinct: &'a std::cell::Cell<usize>,
        state_of: impl Fn(&P) -> &Self::State + 'a,
    ) -> impl FnMut(
        &[(usize, P)],
        &mut EvalContext<'_>,
    ) -> Option<Result<Self::State, InitialStateRefusal>>
           + 'a {
        let mut roots = self.model_roots();
        move |admitted: &[(usize, P)], ctx: &mut EvalContext<'_>| {
            let root = roots.pull(ctx)?;
            Some((|| {
                let (model, index) = root.map_err(InitialStateRefusal::Expansion)?;
                let over = self
                    .over_at(index, ctx)
                    .map_err(InitialStateRefusal::Construction)?;
                let key = self.initial_projection(&model, &over, identity)?;
                // Compare the same pre-settlement projection as the uncapped
                // iterator. No second index or copy of the settled roots.
                for (_, payload) in admitted {
                    let previous = state_of(payload);
                    if self.initial_projection(&previous.model, &previous.over, identity)? == key {
                        return Ok(previous.clone());
                    }
                }
                if observed_distinct.get() >= max_states {
                    return Err(InitialStateRefusal::OverBudget(max_states));
                }
                self.initial_state(&model, &over, ctx)
                    .map_err(InitialStateRefusal::Construction)
            })())
        }
    }

    fn loop_proof_violation<'s>(
        &self,
        state: &'s ProtocolState<M>,
    ) -> Option<&'s ProtocolLoopProofViolation> {
        ProtocolSystem::loop_proof_violation(self, state)
    }

    fn state_key(
        &self,
        state: &Self::State,
        _ctx: &EvalContext<'_>,
    ) -> Result<(Vec<u8>, crate::simulation::StateKey), key::StateKeyError> {
        let bytes = self.key_bytes(state)?;
        Ok((
            bytes.clone(),
            crate::simulation::StateKey::from_canonical_bytes(bytes),
        ))
    }

    fn canonical_state_key(
        &self,
        state: &Self::State,
        _ctx: &EvalContext<'_>,
    ) -> Result<crate::simulation::StateKey, key::StateKeyError> {
        Ok(self
            .key_bytes(state)
            .map(crate::simulation::StateKey::from_canonical_bytes)?)
    }

    /// The position reached by a protocol transition, resolved against this
    /// system's own checked protocol and controls (FSpec FR-828).
    #[implements("FSpec-FR-828-AC-3", "FR-338-AC-27")]
    fn step_position(
        &self,
        transition: Option<&Self::TransitionId>,
    ) -> Option<fsl_semantics::model::object_environment::StepPosition> {
        protocol_step_position(
            self.model.input(),
            &self.protocol_name,
            transition,
            self.identity_limits().input_bytes,
        )
    }

    fn loop_state_key(
        &self,
        state: &Self::State,
        _ctx: &EvalContext<'_>,
    ) -> Result<crate::simulation::StateKey, key::StateKeyError> {
        // Checked temporal atoms currently have no message- or delivery-index
        // read form; keep the explicit seams for future checked-item reads.
        Ok(self.cycle_key_with_reads(
            state,
            self.message_reads.as_ref().unwrap_or(&BTreeSet::new()),
            self.delivery_reads.as_ref().unwrap_or(&BTreeSet::new()),
        )?)
    }

    fn concrete_cycle_step(
        &self,
        source: &Self::State,
        transition: &Self::TransitionId,
        target: &Self::State,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<(Self::TransitionId, Self::State)>, ExpansionFailure> {
        ProtocolSystem::concrete_cycle_step(self, source, transition, target, ctx)
    }

    fn loop_state_key_with_identity(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<crate::simulation::StateKey, key::StateKeyError> {
        match (&self.message_reads, &self.delivery_reads) {
            (Some(messages), Some(deliveries)) => {
                Ok(self.cycle_key_with_reads_and_identity(state, messages, deliveries, identity)?)
            }
            _ => self.encoded_state_key(state, identity, ctx),
        }
    }

    fn concrete_cycle_step_with_identity(
        &self,
        source: &Self::State,
        transition: &Self::TransitionId,
        target: &Self::State,
        identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<
        Option<(Self::TransitionId, Self::State)>,
        crate::simulation::model::ModelKeyExpansionError,
    > {
        ProtocolSystem::concrete_cycle_step_with_identity(
            self, source, transition, target, identity, ctx,
        )
    }

    fn successors_bounded_with_identity(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<
        Bounded<Self::TransitionId, Self::State>,
        crate::simulation::model::ModelKeyExpansionError,
    > {
        let (mut expansion, cut) = self.expand_bounded_with_identity(state, identity, ctx)?;
        self.canonical_successors_with_identity(&mut expansion, identity)?;
        Ok((expansion, cut))
    }

    fn blocked_with_identity(
        &self,
        state: &Self::State,
        prefix: &[&Self::TransitionId],
        identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<BlockedThread>, crate::simulation::model::ModelKeyExpansionError> {
        self.blocked_threads_with_identity(state, prefix, identity, ctx)
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn reported_with_identity(
        &self,
        transition: ProtocolTransition,
        post: &Self::State,
        identity: IdentityLimits,
    ) -> Result<ProtocolTransition, crate::simulation::model::ModelKeyExpansionError> {
        if self.governing.values().any(|model| model.is_weak()) {
            Ok(transition.with_memory(CarriedComponent::of_with_identity(&post.memory, identity)?))
        } else {
            Ok(transition)
        }
    }

    #[implements("FR-1051-AC-43", "FR-259-AC-6", "FR-259-AC-7")]
    fn transition_key(&self, transition: &ProtocolTransition) -> Result<Vec<u8>, EncodingRefusal> {
        key::canonical_bytes(transition, self.identity_limits())
    }

    fn terminal_class(
        &self,
        state: &Self::State,
        expansion: &ProtocolExpansion<M>,
        cut: Cut,
        ctx: &mut EvalContext<'_>,
    ) -> Result<TerminalClass, ExpansionFailure> {
        self.classify(state, expansion, cut, ctx)
    }

    fn counts_step(&self, transition: &ProtocolTransition) -> bool {
        transition.counts()
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn clause_constraints(
        &self,
        authored: &[filament_semantic_value::fairness::FairnessConstraint],
        authored_targets: &[filament_checked::model::protocol::CheckedProtocolFairness],
        transitions: &[ProtocolTransition],
        identity: &dyn Fn(&ProtocolTransition) -> Result<Option<Identity>, EncodingRefusal>,
    ) -> Result<Vec<Constraint>, ConstraintError> {
        let members = self.fairness_set_with_targets(authored, authored_targets)?;
        Ok(protocol_constraints(&members, transitions, |transition| {
            identity(transition)?.ok_or(ConstraintError::Unnumbered)
        })?
        .into_iter()
        .map(|(_, constraint)| constraint)
        .collect())
    }

    fn atom_state<'s>(&self, state: &'s Self::State) -> Cow<'s, ModelSimState> {
        self.memory.atom_values(&state.memory, &state.model)
    }

    fn blocked(
        &self,
        state: &Self::State,
        prefix: &[&ProtocolTransition],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<BlockedThread>, ExpansionFailure> {
        self.blocked_threads(state, prefix, ctx)
    }

    fn successors_bounded(
        &self,
        state: &Self::State,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Bounded<Self::TransitionId, Self::State>, ExpansionFailure> {
        let (mut expansion, cut) = self.expand_bounded(state, ctx)?;
        self.canonical_successors(&mut expansion)?;
        Ok((expansion, cut))
    }

    /// Over a weak `parallel`, `transition` carrying `post`'s memory
    /// component (ADR-025 MK-1).
    fn reported(
        &self,
        transition: ProtocolTransition,
        post: &Self::State,
    ) -> Result<ProtocolTransition, ExpansionFailure> {
        if self.governing.values().any(|model| model.is_weak()) {
            Ok(transition.with_memory(CarriedComponent::of(&post.memory)?))
        } else {
            Ok(transition)
        }
    }
}

/// Admit a protocol root's identity before settling its control or memory.
fn admit_initial_root<T: Clone>(
    admitted: &mut BTreeMap<Vec<u8>, T>,
    key: Vec<u8>,
    max_states: usize,
    ctx: &mut EvalContext<'_>,
    settle: impl FnOnce(&mut EvalContext<'_>) -> Result<T, ProtocolRefusal>,
) -> Result<T, InitialStateRefusal> {
    if let Some(state) = admitted.get(&key) {
        return Ok(state.clone());
    }
    if admitted.len() >= max_states {
        return Err(InitialStateRefusal::OverBudget(max_states));
    }
    let state = settle(ctx).map_err(InitialStateRefusal::Construction)?;
    admitted.insert(key, state.clone());
    Ok(state)
}

impl<'a, M: MemoryModel> ProtocolSystem<'a, M> {
    #[implements("FR-259-AC-6", "FR-259-AC-7", "FR-126-AC-26")]
    fn initial_for_check_using_identity(
        &self,
        max_states: usize,
        identity: IdentityLimits,
    ) -> impl crate::simulation::explore::InitialStream<ProtocolState<M>, InitialStateRefusal> + '_
    {
        let mut admitted = BTreeMap::new();
        RootStream {
            roots: self.model_roots(),
            build: move |root: Result<_, ExpansionFailure>, ctx: &mut EvalContext<'_>| {
                let (model, index): (Rc<ModelSimState>, u128) =
                    root.map_err(InitialStateRefusal::Expansion)?;
                let over = self
                    .over_at(index, ctx)
                    .map_err(InitialStateRefusal::Construction)?;
                let key = self.initial_projection(&model, &over, identity)?;
                admit_initial_root(&mut admitted, key, max_states, ctx, |ctx| {
                    self.initial_state(&model, &over, ctx)
                })
            },
        }
    }

    /// Each generated model state paired with each `over` value, in order;
    /// a stopped model generation is its own item. Each model state is
    /// built when pulled, under the caller's context.
    fn model_roots(&self) -> ModelRoots<'_, 'a> {
        ModelRoots {
            initial: self.model.generated_initial(),
            current: None,
            index: 0,
            over: self.over_values.len(),
        }
    }

    /// Both the semantic model and over input are part of the final root.
    #[implements("FR-126-AC-26", "FR-259-AC-6", "FR-259-AC-7")]
    fn initial_projection(
        &self,
        model: &ModelSimState,
        over: &Value,
        identity: IdentityLimits,
    ) -> Result<Vec<u8>, EncodingRefusal> {
        let mut members = vec![self.model.semantic_enc(model)];
        if self.over_values.len() > 1 {
            members.push(value_enc(over, self.model.typing()));
        }
        self.model
            .canonical()
            .to_vec(
                &Enc::Array(members),
                filament_canonical::Limits::new(identity.input_bytes),
            )
            .map_err(|error| EncodingRefusal::of(&error, identity))
    }

    /// The RFC 8785 bytes of `state`'s key ([`TransitionSystem::key`]),
    /// written without the event writer: the members through the model's
    /// canonical writer, the memory member through [`MemoryModel::key_bytes`].
    #[implements("FR-1051-AC-43", "FR-259-AC-6", "FR-259-AC-7")]
    fn key_bytes(&self, state: &ProtocolState<M>) -> Result<Vec<u8>, EncodingRefusal> {
        let identity = self.identity_limits();
        let limits = filament_canonical::Limits::new(identity.input_bytes);
        let canonical = self.model.canonical();
        let memory = self.memory.key_bytes(&state.memory, canonical, limits);
        Envelope {
            members: &self.key_members(state, false),
            memory: &state.memory,
        }
        .to_vec(canonical, memory.as_deref(), limits)
        .map_err(|error| EncodingRefusal::of(&error, identity))
    }

    /// FR-941: the canonical key of `state`, the one
    /// [`SubjectSystem::canonical_state_key`] gives. It reads no route value,
    /// so an observer the expansion calls back while it holds the route's
    /// context keys a candidate the same way.
    ///
    /// # Errors
    ///
    /// The identity writer's encoding refusal.
    #[implements("FR-941-AC-3")]
    pub fn replay_state_key(
        &self,
        state: &ProtocolState<M>,
    ) -> Result<crate::simulation::StateKey, EncodingRefusal> {
        self.key_bytes(state)
            .map(crate::simulation::StateKey::from_canonical_bytes)
    }
}

// Codec-only scratch. It borrows native values and identity coordinates;
// neither this tree nor its nodes can be supplied by a replay caller.
enum BorrowedKeyPart<'a> {
    Null,
    Bool(bool),
    Text(&'a str),
    Identity(identity::IdentityValue<'a>),
    Tree(&'a Enc),
    Value(&'a Value),
    Semantic(&'a ModelSimState),
    Object(
        Option<&'static str>,
        Vec<(&'static str, BorrowedKeyPart<'a>)>,
    ),
    Array(Vec<BorrowedKeyPart<'a>>),
    Map(Vec<(BorrowedKeyPart<'a>, BorrowedKeyPart<'a>)>),
    Location(&'a Location, Option<&'a crate::simulation::model::Cell>),
    Carried(&'a ra::CarriedView),
    Unsupported(&'static str),
}

struct BorrowedStateMembers<'a> {
    control: Vec<(BorrowedKeyPart<'a>, BorrowedKeyPart<'a>)>,
    queues: Vec<(BorrowedKeyPart<'a>, BorrowedKeyPart<'a>)>,
    roles: Vec<(BorrowedKeyPart<'a>, BorrowedKeyPart<'a>)>,
    observations: Vec<(BorrowedKeyPart<'a>, BorrowedKeyPart<'a>)>,
    bounds: Vec<(BorrowedKeyPart<'a>, BorrowedKeyPart<'a>)>,
}

trait KeyPartsAdmission {
    type Error;
    fn work(&self, units: usize) -> Result<(), Self::Error>;
    fn reserve<T>(&self, list: &mut Vec<T>, extra: usize) -> Result<(), Self::Error>;
    fn strict_identity(&self, reason: &'static str) -> Result<(), Self::Error>;

    fn push<T>(&self, list: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        self.work(1)?;
        self.reserve(list, 1)?;
        list.push(value);
        Ok(())
    }
    fn object<'a, const N: usize>(
        &self,
        tag: Option<&'static str>,
        fields: [(&'static str, BorrowedKeyPart<'a>); N],
    ) -> Result<BorrowedKeyPart<'a>, Self::Error> {
        let mut members = Vec::new();
        self.work(N)?;
        self.reserve(&mut members, N)?;
        members.extend(fields);
        Ok(BorrowedKeyPart::Object(tag, members))
    }
}

// The original infallible key route keeps its original allocation behavior.
// This policy cannot be selected by the strict writer or prefix factory.
struct LegacyKeyParts;
impl KeyPartsAdmission for LegacyKeyParts {
    type Error = std::convert::Infallible;
    fn work(&self, _: usize) -> Result<(), Self::Error> {
        Ok(())
    }
    fn reserve<T>(&self, list: &mut Vec<T>, extra: usize) -> Result<(), Self::Error> {
        list.reserve(extra);
        Ok(())
    }
    fn strict_identity(&self, _: &'static str) -> Result<(), Self::Error> {
        Ok(())
    }
}

impl KeyPartsAdmission for ProtocolKeyScope<'_> {
    type Error = crate::simulation::model::ModelKeyError;
    fn work(&self, units: usize) -> Result<(), Self::Error> {
        ProtocolKeyScope::work(self, units)
    }
    fn reserve<T>(&self, list: &mut Vec<T>, extra: usize) -> Result<(), Self::Error> {
        ProtocolKeyScope::reserve(self, list, extra)
    }
    fn strict_identity(&self, reason: &'static str) -> Result<(), Self::Error> {
        Err(crate::simulation::model::ModelKeyError::Unsupported(reason))
    }
}

/// One protocol key construction under the route's context: it polls the
/// route's cancellation between steps and holds every byte it grows from the
/// route's builder storage until it drops.
struct ProtocolKeyScope<'a> {
    ctx: &'a EvalContext<'a>,
    held: std::cell::RefCell<Option<filament_exact::StorageLease>>,
    identity: IdentityLimits,
    refused: std::cell::RefCell<Option<crate::simulation::model::ModelKeyError>>,
}

impl<'a> ProtocolKeyScope<'a> {
    fn new(identity: IdentityLimits, ctx: &'a EvalContext<'a>) -> Self {
        Self {
            ctx,
            held: std::cell::RefCell::new(None),
            identity,
            refused: std::cell::RefCell::new(None),
        }
    }

    fn poll(&self) -> Result<(), crate::simulation::model::ModelKeyError> {
        if let Some(error) = self.refused.borrow().as_ref() {
            return Err(error.clone());
        }
        self.ctx
            .bounds()
            .poll()
            .map_err(crate::simulation::model::ModelKeyError::from)
    }

    /// Observe cancellation before a step of `count` units of work.
    fn work(&self, _count: usize) -> Result<(), crate::simulation::model::ModelKeyError> {
        self.poll()
    }

    /// Reserve `bytes` of builder storage until this scope drops.
    fn admit(&self, bytes: usize) -> Result<(), crate::simulation::model::ModelKeyError> {
        use crate::simulation::model::ModelKeyError;
        self.poll()?;
        let bytes = u64::try_from(bytes).map_err(|_| ModelKeyError::SizeOverflow)?;
        let lease = self.ctx.builder().reserve(bytes)?;
        let mut held = self.held.borrow_mut();
        match held.as_mut() {
            Some(held) => held.merge(lease).map_err(|_| ModelKeyError::SizeOverflow),
            None => {
                *held = Some(lease);
                Ok(())
            }
        }
    }

    fn reserve<T>(
        &self,
        list: &mut Vec<T>,
        count: usize,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        let needed = list
            .len()
            .checked_add(count)
            .ok_or(crate::simulation::model::ModelKeyError::SizeOverflow)?;
        if needed > list.capacity() {
            let target = list
                .capacity()
                .checked_mul(2)
                .ok_or(crate::simulation::model::ModelKeyError::SizeOverflow)?
                .max(needed);
            let bytes = target
                .checked_mul(size_of::<T>())
                .ok_or(crate::simulation::model::ModelKeyError::SizeOverflow)?;
            self.admit(bytes)?;
            list.try_reserve_exact(target - list.len()).map_err(|_| {
                crate::simulation::model::ModelKeyError::Encoding(EncodingRefusal::Allocation {
                    requested: bytes,
                })
            })?;
        }
        Ok(())
    }

    fn fail(&self, error: crate::simulation::model::ModelKeyError) -> Error {
        let mut first = self.refused.borrow_mut();
        if first.is_none() {
            *first = Some(error);
        }
        Error::ReservationDenied { requested: 0 }
    }

    fn finish<T>(
        &self,
        result: Result<T, Error>,
    ) -> Result<T, crate::simulation::model::ModelKeyError> {
        let native_allocation =
            self.refused.borrow().is_none() && matches!(&result, Err(Error::Allocation { .. }));
        if self.refused.borrow().is_none() && !native_allocation {
            self.poll()?;
        }
        if let Some(error) = self.refused.borrow_mut().take() {
            return Err(error);
        }
        result.map_err(|error| match error {
            Error::Allocation { .. } | Error::Limit(_) => {
                crate::simulation::model::ModelKeyError::Encoding(EncodingRefusal::of(
                    &error,
                    self.identity,
                ))
            }
            _ => crate::simulation::model::ModelKeyError::Unsupported("protocol key encoding"),
        })
    }

    fn canonical(
        &self,
        encode: impl FnOnce(&mut Writer<'_, ProtocolKeyOutput<'_, '_>>) -> Result<(), Error>,
    ) -> Result<Vec<u8>, crate::simulation::model::ModelKeyError> {
        self.poll()?;
        let mut output = ProtocolKeyOutput {
            scope: self,
            bytes: Vec::new(),
        };
        let mut admission = ProtocolKeyReservation(self);
        let mut writer = Writer::with_reservation(
            &mut output,
            filament_canonical::Limits::new(self.identity.input_bytes),
            &mut admission,
        );
        let result = encode(&mut writer).and_then(|()| writer.finish().map(|_| ()));
        self.finish(result)?;
        Ok(output.bytes)
    }
}

struct ProtocolKeyReservation<'s, 'a>(&'s ProtocolKeyScope<'a>);
impl filament_canonical::Reservation for ProtocolKeyReservation<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        self.0.admit(bytes).map_err(|error| {
            self.0.fail(error);
            filament_canonical::ReservationDenied
        })
    }
    fn request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), filament_canonical::ReservationDenied> {
        let result = match request {
            filament_canonical::ReservationRequest::Work { units, .. } => self.0.work(units),
            filament_canonical::ReservationRequest::Capacity { bytes }
            | filament_canonical::ReservationRequest::Initialized { bytes, .. } => {
                self.0.admit(bytes)
            }
            _ => Err(crate::simulation::model::ModelKeyError::Unsupported(
                "canonical admission request",
            )),
        };
        result.map_err(|error| {
            self.0.fail(error);
            filament_canonical::ReservationDenied
        })
    }
}
struct ProtocolKeyOutput<'s, 'a> {
    scope: &'s ProtocolKeyScope<'a>,
    bytes: Vec<u8>,
}
impl Sink for ProtocolKeyOutput<'_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.scope
            .work(bytes.len())
            .and_then(|()| self.scope.reserve(&mut self.bytes, bytes.len()))
            .map_err(|error| self.scope.fail(error))?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}
impl BorrowedKeyPart<'_> {
    fn retained<M: MemoryModel>(
        self,
        system: &ProtocolSystem<'_, M>,
        state: &ProtocolState<M>,
    ) -> Enc {
        match self {
            Self::Null => Enc::Null,
            Self::Bool(value) => Enc::Bool(value),
            Self::Text(text) => Enc::text(text),
            Self::Identity(value) => value.retained(),
            Self::Tree(value) => value.clone(),
            Self::Value(value) => value_enc(value, system.model.typing()),
            Self::Semantic(value) => system.model.semantic_enc(value),
            Self::Object(tag, members) => {
                let members = members
                    .into_iter()
                    .map(|(name, value)| (name, value.retained(system, state)))
                    .collect();
                match tag {
                    Some(tag) => Enc::tagged(tag, members),
                    None => Enc::Object(members),
                }
            }
            Self::Array(items) => Enc::Array(
                items
                    .into_iter()
                    .map(|value| value.retained(system, state))
                    .collect(),
            ),
            Self::Map(items) => map_enc(
                items
                    .into_iter()
                    .map(|(key, value)| {
                        (key.retained(system, state), value.retained(system, state))
                    })
                    .collect(),
            ),
            Self::Location(location, cell) => access::location_enc(location, cell),
            Self::Carried(carried) => system.memory.carried_key(&state.memory, carried).0,
            Self::Unsupported(reason) => Enc::Unencodable(reason),
        }
    }

    fn write<M: MemoryModel, S: Sink + ?Sized>(
        &self,
        system: &ProtocolSystem<'_, M>,
        scope: &ProtocolKeyScope<'_>,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), Error> {
        scope.work(1).map_err(|error| scope.fail(error))?;
        match self {
            Self::Null => writer.null(),
            Self::Bool(value) => writer.bool(*value),
            Self::Text(value) => writer.string(value),
            Self::Identity(value) => value.write_funded(writer, &mut |reason| {
                scope.fail(crate::simulation::model::ModelKeyError::Unsupported(reason))
            }),
            Self::Tree(value) => value.encode_protocol_wire_into(writer, &mut |reason| {
                scope.fail(crate::simulation::model::ModelKeyError::Unsupported(reason))
            }),
            Self::Value(value) => encode::write_value_into(
                value,
                system.model.typing(),
                scope.identity,
                scope.ctx,
                writer,
            )
            .map_err(|error| scope.fail(error)),
            Self::Semantic(value) => system
                .model
                .write_semantic_into(value, scope.identity, scope.ctx, writer)
                .map_err(|error| scope.fail(error)),
            Self::Object(tag, members) => {
                writer.begin_object()?;
                if let Some(tag) = tag {
                    writer.name("type")?;
                    writer.string(tag)?;
                }
                for (name, value) in members {
                    writer.name(name)?;
                    value.write(system, scope, writer)?;
                }
                writer.end_object()
            }
            Self::Array(items) => {
                writer.begin_array()?;
                for item in items {
                    item.write(system, scope, writer)?;
                }
                writer.end_array()
            }
            Self::Map(entries) => {
                let mut keys = Vec::new();
                for (at, (key, _)) in entries.iter().enumerate() {
                    scope.work(1).map_err(|error| scope.fail(error))?;
                    let bytes = scope
                        .canonical(|writer| key.write(system, scope, writer))
                        .map_err(|error| scope.fail(error))?;
                    scope
                        .push(&mut keys, (bytes, at))
                        .map_err(|error| scope.fail(error))?;
                }
                encode::sort_admitted(
                    &mut keys,
                    |left, right| left.0.len().min(right.0.len()).saturating_add(1),
                    |left, right| left.0.cmp(&right.0),
                    writer,
                )?;
                writer.begin_object()?;
                writer.name("type")?;
                writer.string("map")?;
                writer.name("entries")?;
                writer.begin_array()?;
                for (_, at) in keys {
                    writer.begin_object()?;
                    writer.name("key")?;
                    entries[at].0.write(system, scope, writer)?;
                    writer.name("value")?;
                    entries[at].1.write(system, scope, writer)?;
                    writer.end_object()?;
                }
                writer.end_array()?;
                writer.end_object()
            }
            Self::Location(..) | Self::Carried(_) => Err(scope.fail(
                crate::simulation::model::ModelKeyError::Unsupported(
                    "memory access/carried-view identity projection",
                ),
            )),
            Self::Unsupported(reason) => {
                Err(scope.fail(crate::simulation::model::ModelKeyError::Unsupported(reason)))
            }
        }
    }
}

impl<M: MemoryModel> ProtocolSystem<'_, M> {
    /// The original native full-state identity, without the exploration quotient.
    ///
    /// The context must be the operation's original route context. Memory owners without an admitted projection refuse explicitly.
    /// This method imports no state and changes no state or search policy.
    ///
    /// # Errors
    /// Returns the original construction/admission/cancellation refusal.
    #[implements("FR-120-AC-42")]
    pub fn concrete_key_with_budget(
        &self,
        state: &ProtocolState<M>,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<crate::simulation::StateKey, crate::simulation::model::ModelKeyError> {
        let scope = ProtocolKeyScope::new(identity, ctx);
        let members = self.borrowed_key_members(state, false, &scope)?;
        let bytes = scope.canonical(|writer| {
            writer.begin_object()?;
            for (name, value) in &members {
                writer.name(name)?;
                value.write(self, &scope, writer)?;
            }
            writer.name(Envelope::<M::Component>::MEMORY)?;
            self.memory
                .write_component_into(&state.memory, identity, writer)
                .map_err(|error| scope.fail(error))?;
            writer.end_object()
        })?;
        let result = crate::simulation::model::from_canonical_bytes_with_budget(bytes, ctx);
        let refused = scope.refused.borrow_mut().take();
        match refused {
            Some(error) => Err(error),
            None => result,
        }
    }

    fn borrowed_rest(&self, rest: Rest) -> Result<(RestKind, Option<&str>), ProtocolRefusal> {
        let named = |kind, node| Ok((kind, Some(self.program.text(node)?)));
        match rest {
            Rest::Node(node) | Rest::Await(node) | Rest::Check(node) => named(RestKind::Node, node),
            Rest::Fork(node) => named(RestKind::Fork, node),
            Rest::Join(node) => named(RestKind::Join, node),
            Rest::Finish => named(RestKind::Node, self.program.finish.node),
            Rest::Compensate(template) => {
                Ok((RestKind::Node, Some(&self.program.template(template)?.name)))
            }
            Rest::Retry(template) => Ok((
                RestKind::RetryPoint,
                Some(&self.program.template(template)?.name),
            )),
            Rest::End => Ok((RestKind::End, None)),
        }
    }

    // This is the sole PS-8 field table. The legacy route retains its trees;
    // the strict route writes the same borrowed entries under original controls.
    #[implements("FR-205-AC-9")]
    fn borrowed_key_members<'p, A: KeyPartsAdmission>(
        &'p self,
        state: &'p ProtocolState<M>,
        quotient: bool,
        scope: &A,
    ) -> Result<Vec<(&'static str, BorrowedKeyPart<'p>)>, A::Error> {
        use identity::IdentityValue as Id;
        use BorrowedKeyPart as Part;
        macro_rules! tag {
            ($tag:expr $(, $name:literal => $value:expr)* $(,)?) => {
                scope.object(Some($tag), [$(($name, $value)),*])?
            };
        }
        let ordinal = |value| Part::Identity(Id::Ordinal(value));
        let mut control = Vec::new();
        let mut observations = Vec::new();
        let mut roles = Vec::new();
        let mut queues = Vec::new();
        let mut bounds = Vec::new();
        if self.over_values.len() > 1 {
            scope.push(
                &mut observations,
                (tag!("protocol-over"), Part::Value(&state.over)),
            )?;
        }
        for (instance_ordinal, instance) in &state.instances {
            scope.work(instance.lifecycle.registrations.len().saturating_add(1))?;
            scope.push(
                &mut control,
                (
                    tag!("protocol-instance", "ordinal" => ordinal(*instance_ordinal)),
                    tag!("instance-state", "finished" => Part::Bool(false),
                    "recovery_summary" => Part::Text(instance.recovery_summary())),
                ),
            )?;
            for (path, thread) in &instance.threads {
                scope.work(1)?;
                let rest = self.borrowed_rest_key_part(thread.rest);
                let mut members = Vec::new();
                scope.push(&mut members, ("rest", rest))?;
                scope.push(
                    &mut members,
                    ("disposition", Part::Text(thread.disposition.text())),
                )?;
                if let Some(pending) = &thread.pending_access {
                    // Pending weak-memory reads require that memory owner's
                    // own identity capability. Do not inspect or clone them
                    // on the strict path while that capability is unavailable.
                    scope.strict_identity("pending memory access identity")?;
                    let transition = &pending.transition;
                    let mut reads = Vec::new();
                    for location in &pending.locations {
                        scope.work(1)?;
                        let Some(read) = pending.reads.get(location) else {
                            continue;
                        };
                        scope.push(&mut reads, tag!("pending-access-read",
                            "location" => Part::Location(location,self.potential.cell(location)),
                            "value" => read.value.as_ref().map_or(Part::Null, |value| Part::Value(value)),
                            "read_depth" => ordinal(read.choice.depth),
                        ))?;
                    }
                    let mut transition_arguments = Vec::new();
                    for argument in transition.arguments() {
                        scope.push(&mut transition_arguments, Part::Text(argument))?;
                    }
                    let mut arguments = Vec::new();
                    for argument in &pending.arguments {
                        scope.push(&mut arguments, Part::Tree(argument))?;
                    }
                    let mut locations = Vec::new();
                    for location in &pending.locations {
                        scope.push(
                            &mut locations,
                            Part::Location(location, self.potential.cell(location)),
                        )?;
                    }
                    scope.push(&mut members,("pending_access",tag!("pending-access",
                        "transition" => tag!("model-transition",
                            "operation" => Part::Text(transition.operation()),
                            "receiver" => transition.receiver().map_or(Part::Null,Part::Text),
                            "arguments" => Part::Array(transition_arguments),
                        ),
                        "receiver" => Part::Tree(&pending.receiver),
                        "arguments" => Part::Array(arguments),
                        "locations" => Part::Array(locations),
                        "reads" => Part::Array(reads),
                    )))?;
                }
                scope.work(path.steps.len())?;
                let path_work = path.steps.iter().fold(2usize, |units, step| {
                    units.saturating_add(step.text_len()).saturating_add(2)
                });
                let tree_height =
                    (usize::BITS - instance.lifecycle.compensating.len().leading_zeros()) as usize;
                scope.work(
                    path_work.saturating_mul(tree_height.saturating_mul(2).saturating_add(1)),
                )?;
                if let Some(compensating) = instance.lifecycle.compensating.get(path) {
                    let registered = &compensating.registration;
                    let key = match self.program.template(registered.template) {
                        Ok(template) => Part::Identity(Id::RegistrationParts(
                            &template.name,
                            &registered.thread,
                            registered.ordinal,
                        )),
                        Err(_) => Part::Unsupported("a registration"),
                    };
                    scope.push(&mut members, ("registration", key))?;
                }
                scope.push(
                    &mut control,
                    (
                        Part::Identity(Id::Thread(path)),
                        Part::Object(Some("thread-state"), members),
                    ),
                )?;
            }
            for ((path, at), pending) in &instance.pending_sends {
                scope.work(1)?;
                scope.push(
                    &mut control,
                    (
                        tag!("send-pending", "instance" => ordinal(*instance_ordinal),
                        "thread" => Part::Identity(Id::Thread(path)),
                        "node" => self.borrowed_node_key_part(*at,"a pending send node")),
                        tag!("pending-send-state", "remaining" => ordinal(pending.remaining),
                        "payload" => Part::Tree(&pending.enc),
                        "message" => Part::Identity(Id::Message(&pending.message)),
                        "next_delivery" => ordinal(pending.next_delivery)),
                    ),
                )?;
            }
            for (key, parallel) in &instance.parallels {
                scope.work(1)?;
                let mut dispositions = Vec::new();
                for (label, disposition) in &parallel.dispositions {
                    scope.push(
                        &mut dispositions,
                        (
                            tag!("text", "value" => Part::Text(label)),
                            tag!("text", "value" => Part::Text(disposition.text())),
                        ),
                    )?;
                }
                scope.push(&mut control,(
                    tag!("parallel-instance", "parent" => Part::Identity(Id::Thread(&key.parent)),
                        "node" => self.borrowed_node_key_part(key.node,"a parallel node"), "ordinal" => ordinal(key.ordinal)),
                    tag!("parallel-state", "settled" => Part::Bool(parallel.settled),
                        "dispositions" => Part::Map(dispositions)),
                ))?;
            }
            for (thread, environment) in &instance.environments {
                scope.work(1)?;
                for (at, bound) in environment {
                    scope.work(1)?;
                    scope.push(&mut observations,(
                        tag!("binder", "node" => self.borrowed_node_key_part(*at,"a binder node"), "thread" => Part::Identity(Id::Thread(thread))),
                        Part::Tree(&bound.enc),
                    ))?;
                }
            }
            for ((at, thread), counter) in &instance.counters {
                scope.work(1)?;
                scope.push(&mut bounds,(
                    tag!("repeat-counter", "node" => self.borrowed_node_key_part(*at,"a repeat node"), "thread" => Part::Identity(Id::Thread(thread))),
                    tag!("integer", "value" => ordinal(*counter)),
                ))?;
            }
            for ((at, thread), value) in &instance.loop_variants {
                scope.work(1)?;
                scope.push(&mut bounds,(
                    tag!("loop-proof-variant", "node" => self.borrowed_node_key_part(*at,"a repeat node"), "thread" => Part::Identity(Id::Thread(thread))),
                    Part::Value(value),
                ))?;
            }
            if let Some(violation) = &instance.loop_proof_violation {
                scope.push(&mut bounds,(
                    tag!("loop-proof-violation", "node" => self.borrowed_node_key_part(violation.repeat,"a repeat node")),
                    tag!("failure",
                        "kind" => Part::Text(match violation.kind { ProtocolLoopProofKind::Invariant => "invariant", ProtocolLoopProofKind::Termination => "termination" }),
                        "failure" => Part::Text(match &violation.failure {
                            ProtocolLoopProofFailure::InvariantFalse => "invariant-false",
                            ProtocolLoopProofFailure::Undefined => "undefined",
                            ProtocolLoopProofFailure::VariantDidNotDecrease => "variant-did-not-decrease",
                            ProtocolLoopProofFailure::VariantBelowFloor => "variant-below-floor",
                            ProtocolLoopProofFailure::FamilyIncomplete(_) => "family-semantic-incomplete",
                            ProtocolLoopProofFailure::EvaluationRefused => "evaluation-refused",
                        }),
                    ),
                ))?;
            }
            for ((at, thread), counter) in &instance.message_ordinals {
                scope.work(1)?;
                scope.push(&mut bounds,(
                    tag!("message-ordinal", "node" => self.borrowed_node_key_part(*at,"a send node"), "thread" => Part::Identity(Id::Thread(thread))),
                    tag!("integer", "value" => ordinal(*counter)),
                ))?;
            }
            for ((at, thread), counter) in &instance.effect_ordinals {
                scope.work(1)?;
                if quotient && !self.effect_reads.reads(*at) {
                    continue;
                }
                scope.push(&mut bounds,(
                    tag!("business-effect-ordinal", "node" => self.borrowed_node_key_part(*at,"an effect node"), "thread" => Part::Identity(Id::Thread(thread))),
                    tag!("integer", "value" => ordinal(*counter)),
                ))?;
            }
            for (message, next) in &instance.next_deliveries {
                scope.work(1)?;
                scope.push(
                    &mut bounds,
                    (
                        tag!("next-delivery", "message" => Part::Identity(Id::Message(message))),
                        tag!("integer", "value" => ordinal(*next)),
                    ),
                )?;
            }
            for (capture, bound) in self.program.captures.iter().zip(&instance.captures) {
                scope.work(1)?;
                scope.push(&mut observations,(
                    tag!("capture", "instance" => ordinal(*instance_ordinal), "name" => Part::Text(&capture.name)),
                    Part::Tree(&bound.enc),
                ))?;
            }
            if let (true, Some(trigger)) = (self.program.trigger_read, &instance.trigger) {
                scope.push(
                    &mut observations,
                    (
                        tag!("activation", "instance" => ordinal(*instance_ordinal)),
                        Part::Tree(&trigger.enc),
                    ),
                )?;
            }
            for (key, registration) in &instance.lifecycle.registrations {
                scope.work(1)?;
                let Ok(template) = self.program.template(key.template) else {
                    scope.push(
                        &mut control,
                        (Part::Unsupported("a registration"), Part::Null),
                    )?;
                    continue;
                };
                let mut captures = Vec::new();
                for ((name, _), bound) in template
                    .registration
                    .iter()
                    .chain(&template.activation)
                    .zip(&registration.captures)
                {
                    scope.work(1)?;
                    scope.push(
                        &mut captures,
                        (
                            tag!("text", "value" => Part::Text(name)),
                            Part::Tree(&bound.enc),
                        ),
                    )?;
                }
                let mut attempts = Vec::new();
                for attempt in &registration.attempts {
                    scope.work(1)?;
                    let mut members = Vec::new();
                    scope.push(&mut members, ("record", Part::Tree(&attempt.record)))?;
                    scope.push(&mut members, ("outcome", Part::Text(attempt.outcome)))?;
                    if let Some(retry_of) = attempt.retry_of {
                        scope.push(&mut members, ("retry_of", ordinal(retry_of)))?;
                    }
                    scope.push(
                        &mut attempts,
                        Part::Object(Some("compensation-attempt"), members),
                    )?;
                }
                let mut members = Vec::new();
                scope.push(
                    &mut members,
                    ("status", Part::Text(registration.status.text())),
                )?;
                scope.push(&mut members, ("captures", Part::Map(captures)))?;
                scope.push(&mut members, ("attempts", Part::Array(attempts)))?;
                let recovery = match registration.status {
                    Status::Activated => Some("pending"),
                    Status::Recovered => Some("successful"),
                    Status::Unrecovered => Some("failed"),
                    Status::TimedOut => Some("timed-out"),
                    Status::Registered | Status::Closed => None,
                };
                if let Some(recovery) = recovery {
                    scope.push(&mut members, ("recovery", Part::Text(recovery)))?;
                }
                scope.push(
                    &mut control,
                    (
                        Part::Identity(Id::RegistrationParts(
                            &template.name,
                            &key.thread,
                            key.ordinal,
                        )),
                        Part::Object(Some("registration-state"), members),
                    ),
                )?;
            }
            for at in &instance.lifecycle.committed {
                scope.work(1)?;
                scope.push(&mut control,(
                    tag!("commit", "instance" => ordinal(*instance_ordinal), "node" => self.borrowed_node_key_part(*at,"a commit node")),
                    tag!("commit-state", "occurred" => Part::Bool(true)),
                ))?;
            }
            for (thread, compensating) in &instance.lifecycle.compensating {
                scope.work(1)?;
                if let Some(attempt) = &compensating.attempt {
                    scope.push(
                        &mut observations,
                        (
                            tag!("attempt-record", "thread" => Part::Identity(Id::Thread(thread))),
                            Part::Tree(&attempt.enc),
                        ),
                    )?;
                }
                scope.push(
                    &mut bounds,
                    (
                        tag!("attempt-count", "thread" => Part::Identity(Id::Thread(thread))),
                        tag!("integer", "value" => ordinal(compensating.count)),
                    ),
                )?;
            }
            for (key, entries) in &instance.queues {
                scope.work(1)?;
                let Some(channel) = self.program.channels.get(key.channel) else {
                    scope.push(
                        &mut queues,
                        (Part::Unsupported("a queue's channel"), Part::Null),
                    )?;
                    continue;
                };
                let (kind, fifo) = match &key.fifo {
                    Some(fifo) => ("sequence", Part::Tree(&fifo.enc)),
                    None if channel.send_ordered => ("sequence", Part::Null),
                    None => ("bag", Part::Null),
                };
                let mut elements = Vec::new();
                for entry in entries {
                    scope.work(1)?;
                    let element = match &entry.carried {
                        Some(carried) => {
                            let mut fields = Vec::new();
                            scope.push(&mut fields, ("entry", Part::Tree(&entry.enc)))?;
                            scope.push(
                                &mut fields,
                                (self.memory.carried_member(), Part::Carried(carried)),
                            )?;
                            Part::Object(None, fields)
                        }
                        None => Part::Tree(&entry.enc),
                    };
                    scope.push(&mut elements, element)?;
                }
                scope.push(&mut queues,(
                    tag!("queue", "instance" => ordinal(*instance_ordinal), "channel" => Part::Text(&channel.name), "fifo_key" => fifo),
                    tag!(kind, "elements" => Part::Array(elements)),
                ))?;
            }
            for (index, replicated) in self.program.replicated.iter().enumerate() {
                scope.work(1)?;
                let mut instances = Vec::new();
                scope.work(
                    (usize::BITS - instance.lifecycle.roles.len().leading_zeros()) as usize + 1,
                )?;
                if let Some(objects) = instance.lifecycle.roles.get(&index) {
                    for (object, status) in objects {
                        scope.work(1)?;
                        scope.push(
                            &mut instances,
                            (
                                Part::Identity(Id::Reference(object)),
                                tag!("text", "value" => Part::Text(status.text())),
                            ),
                        )?;
                    }
                }
                scope.push(&mut roles,(
                    tag!("role", "instance" => ordinal(*instance_ordinal), "role" => Part::Text(&replicated.name)),
                    Part::Map(instances),
                ))?;
            }
            for (role, model) in &self.roles {
                scope.work(1)?;
                scope.push(&mut roles,(
                    tag!("role", "instance" => ordinal(*instance_ordinal), "role" => Part::Text(role)),
                    tag!("model-binding", "selection" => Part::Text(model)),
                ))?;
            }
        }
        if state.instances.is_empty() {
            for (role, model) in &self.whole_model_roles {
                scope.work(1)?;
                scope.push(
                    &mut roles,
                    (
                        tag!("role", "instance" => Part::Text("0"), "role" => Part::Text(role)),
                        tag!("model-binding", "selection" => Part::Text(model)),
                    ),
                )?;
            }
        }
        self.borrowed_state_members(
            state,
            scope,
            BorrowedStateMembers {
                control,
                queues,
                roles,
                observations,
                bounds,
            },
        )
    }

    #[implements("FR-205-AC-9")]
    fn borrowed_rest_key_part<'p>(&'p self, rest: Rest) -> BorrowedKeyPart<'p> {
        use identity::IdentityValue as Id;
        use BorrowedKeyPart as Part;
        match self.borrowed_rest(rest) {
            Ok((kind, node)) => Part::Identity(Id::Rest(kind, node)),
            Err(_) => Part::Unsupported("a rest point"),
        }
    }

    #[implements("FR-205-AC-9")]
    fn borrowed_node_key_part<'p>(
        &'p self,
        node: filament_checked::model::protocol::ProtocolNodeId,
        reason: &'static str,
    ) -> BorrowedKeyPart<'p> {
        use BorrowedKeyPart as Part;
        self.program
            .text(node)
            .map_or(Part::Unsupported(reason), Part::Text)
    }

    #[implements("FR-205-AC-9")]

    fn borrowed_state_members<'p, A: KeyPartsAdmission>(
        &self,
        state: &'p ProtocolState<M>,
        scope: &A,
        parts: BorrowedStateMembers<'p>,
    ) -> Result<Vec<(&'static str, BorrowedKeyPart<'p>)>, A::Error> {
        let BorrowedStateMembers {
            control,
            queues,
            roles,
            observations,
            bounds,
        } = parts;
        use BorrowedKeyPart as Part;
        let mut members = Vec::new();
        scope.push(&mut members, ("type", Part::Text("simulation-state")))?;
        scope.push(&mut members, ("semantic", Part::Semantic(&state.model)))?;
        scope.push(&mut members, ("control", Part::Map(control)))?;
        scope.push(&mut members, ("queues", Part::Map(queues)))?;
        scope.push(&mut members, ("roles", Part::Map(roles)))?;
        scope.push(&mut members, ("observations", Part::Map(observations)))?;
        scope.push(&mut members, ("bounds", Part::Map(bounds)))?;
        Ok(members)
    }
}

/// Only the subject's declared over binder has a known population origin.
/// Generated payloads and references nested inside values have no such
/// origin, even when the same object belongs to an observed population.
fn package_binder_value(
    value: Option<Value>,
    binder: &filament_contract_model::CheckedNodeId,
    over_binder: &filament_contract_model::CheckedNodeId,
    over: &ModelInstance,
    ctx: &EvalContext<'_>,
) -> Result<crate::value::ProtocolSuppliedValue, ExpansionFailure> {
    let mut references = Vec::new();
    if binder == over_binder && matches!(&value, Some(Value::Reference(_))) {
        references.push(crate::value::ProtocolReferenceOccurrence {
            path: Vec::new(),
            population: fsl_semantics::model::key::population_node_key(
                &over.population,
                ctx.bounds(),
                ctx.builder(),
            )?,
        });
    }
    let value = match value {
        Some(value) => crate::value::SuppliedValue::Value(value),
        None => crate::value::SuppliedValue::Unavailable(BROKEN),
    };
    Ok(crate::value::ProtocolSuppliedValue { value, references })
}

/// The identity limits exploration encodes under.
fn identity_limits() -> filament_semantic_value::identity_limits::IdentityLimits {
    filament_semantic_value::identity_limits::IdentityLimits::default()
}

/// FR-120 "Contract clauses": an undecided protocol slot as data.
fn undetermined(node: &str, outcome: crate::simulation::model::ClauseOutcome) -> ModelFinding {
    ModelFinding::ProtocolExpressionUndetermined {
        node: node.to_owned(),
        evaluation: std::sync::Arc::new(outcome),
    }
}

impl PackageProgramRefusal {
    /// Retain the protocol runtime's named capability boundaries and typed
    /// parameter refusals when admitting a native execution program.
    pub fn into_protocol(self) -> ProtocolRefusal {
        match self {
            PackageProgramRefusal::Memory(refusal) => ProtocolRefusal::Memory(refusal),
            PackageProgramRefusal::Unsupported(operation) => {
                ProtocolRefusal::Unsupported(Unsupported::PackageControl(operation))
            }
            PackageProgramRefusal::CorrelationProvenance(cause) => {
                ProtocolRefusal::Unsupported(Unsupported::PackageCorrelationProvenance(cause))
            }
            PackageProgramRefusal::RepeatProof { .. } => {
                ProtocolRefusal::Unsupported(Unsupported::PackageRepeatProof)
            }
            PackageProgramRefusal::ParameterType {
                package,
                node,
                failure,
            } => ProtocolRefusal::PackageParameterType {
                package,
                node,
                failure,
            },
            PackageProgramRefusal::Fault(fault) => ProtocolRefusal::Fault(fault),
            PackageProgramRefusal::CatalogFault(code) => ProtocolRefusal::CatalogFault(code),
            PackageProgramRefusal::Stopped(stop) => ProtocolRefusal::Stopped(stop),
            PackageProgramRefusal::Allocation { requested_bytes } => {
                ProtocolRefusal::Allocation { requested_bytes }
            }
            _ => ProtocolRefusal::fault("a-selected-package-protocol-builds"),
        }
    }
}

#[implements("FR-895-AC-54")]
fn own_bound(
    value: &Bound,
    scope: &crate::simulation::model::OwnershipScope<'_>,
) -> Result<(), crate::simulation::model::ModelKeyError> {
    scope.visit()?;
    if let Some(value) = &value.value {
        crate::simulation::model::own_value(value, scope)?;
    }
    value.enc.admit_prefix_ownership(scope)
}

#[implements("FR-895-AC-54")]
fn own_registered(
    value: &Registered,
    scope: &crate::simulation::model::OwnershipScope<'_>,
) -> Result<(), crate::simulation::model::ModelKeyError> {
    scope.visit()?;
    value.thread.admit_prefix_ownership(scope)
}

impl Thread {
    #[implements("FR-895-AC-54")]
    fn admit_prefix_ownership(
        &self,
        scope: &crate::simulation::model::OwnershipScope<'_>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        use crate::simulation::model::{own_transition, own_value};
        scope.visit()?;
        scope.visit()?; // rest and disposition are inline
        if let Some((owner, branch)) = &self.owner {
            scope.visit()?;
            owner.parent.admit_prefix_ownership(scope)?;
            scope.text(|| branch)?;
        }
        if let Some(pending) = &self.pending_access {
            scope.visit()?;
            own_transition(&pending.transition, scope)?;
            pending.receiver.admit_prefix_ownership(scope)?;
            scope.vector(&pending.arguments, |value| {
                value.admit_prefix_ownership(scope)
            })?;
            scope.vector(&pending.locations, |value| {
                identity::own_location(value, scope)
            })?;
            scope.map(&pending.reads, |location, read| {
                identity::own_location(location, scope)?;
                scope.visit()?;
                if let Some(value) = &read.value {
                    own_value(value, scope)?;
                }
                scope.optional_text(|| read.key.as_deref())?;
                scope.visit() // ReadChoice is Copy, depth inline
            })?;
        }
        Ok(())
    }
}

impl Instance {
    #[implements("FR-895-AC-54")]
    fn admit_prefix_ownership(
        &self,
        scope: &crate::simulation::model::OwnershipScope<'_>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        use crate::simulation::model::{own_reference, own_semantic_incomplete, own_value};
        scope.visit()?;
        own_value(&self.over, scope)?;
        if let Some(trigger) = &self.trigger {
            own_bound(trigger, scope)?;
        }
        scope.vector(&self.captures, |value| own_bound(value, scope))?;
        scope.map(&self.lifecycle.roles, |_, roles| {
            scope.map(roles, |object, _| own_reference(object, scope))
        })?;
        scope.map(&self.threads, |path, thread| {
            path.admit_prefix_ownership(scope)?;
            thread.admit_prefix_ownership(scope)
        })?;
        scope.map(&self.parallels, |key, parallel| {
            scope.visit()?;
            key.parent.admit_prefix_ownership(scope)?;
            scope.visit()?;
            scope.map(&parallel.dispositions, |name, _| scope.text(|| name))
        })?;
        scope.map(&self.environments, |path, values| {
            path.admit_prefix_ownership(scope)?;
            scope.map(values, |_, bound| own_bound(bound, scope))
        })?;
        scope.map(&self.counters, |(_, path), _| {
            path.admit_prefix_ownership(scope)
        })?;
        scope.map(&self.loop_variants, |(_, path), value| {
            path.admit_prefix_ownership(scope)?;
            own_value(value, scope)
        })?;
        if let Some(violation) = &self.loop_proof_violation {
            scope.visit()?;
            scope.visit()?;
            if let ProtocolLoopProofFailure::FamilyIncomplete(cause) = &violation.failure {
                own_semantic_incomplete(cause, scope)?;
            }
        }
        scope.map(&self.message_ordinals, |(_, path), _| {
            path.admit_prefix_ownership(scope)
        })?;
        scope.map(&self.effect_ordinals, |(_, path), _| {
            path.admit_prefix_ownership(scope)
        })?;
        scope.map(&self.next_deliveries, |message, _| {
            message.admit_prefix_ownership(scope)
        })?;
        scope.map(&self.queues, |key, entries| {
            scope.visit()?;
            if let Some(fifo) = &key.fifo {
                scope.visit()?;
                scope.bytes(&fifo.bytes)?;
                fifo.enc.admit_prefix_ownership(scope)?;
            }
            scope.vector(entries, |entry| {
                scope.visit()?;
                entry.message.admit_prefix_ownership(scope)?;
                own_value(&entry.payload, scope)?;
                entry.enc.admit_prefix_ownership(scope)?;
                scope.bytes(&entry.bytes)?;
                if entry.carried.is_some() {
                    return Err(crate::simulation::model::ModelKeyError::Unsupported(
                        "native prefix carried memory ownership",
                    ));
                }
                Ok(())
            })
        })?;
        scope.map(&self.pending_sends, |(path, _), send| {
            path.admit_prefix_ownership(scope)?;
            scope.visit()?;
            own_value(&send.payload, scope)?;
            send.enc.admit_prefix_ownership(scope)?;
            send.message.admit_prefix_ownership(scope)
        })?;
        scope.map(&self.lifecycle.registrations, |registered, registration| {
            own_registered(registered, scope)?;
            scope.visit()?;
            scope.vector(&registration.captures, |bound| own_bound(bound, scope))?;
            scope.vector(&registration.attempts, |attempt| {
                scope.visit()?;
                attempt.record.admit_prefix_ownership(scope)
            })
        })?;
        scope.map(&self.lifecycle.compensating, |path, compensating| {
            path.admit_prefix_ownership(scope)?;
            scope.visit()?;
            own_registered(&compensating.registration, scope)?;
            if let Some(attempt) = &compensating.attempt {
                own_bound(attempt, scope)?;
            }
            Ok(())
        })?;
        scope.set(&self.lifecycle.committed, |_| Ok(()))
    }
}

impl<M: MemoryModel> ProtocolState<M> {
    #[implements("FR-895-AC-54")]
    fn admit_prefix_ownership(
        &self,
        scope: &crate::simulation::model::OwnershipScope<'_>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        scope.visit()?;
        self.model.admit_prefix_ownership(scope)?;
        scope.map(&self.instances, |_, instance| {
            instance.admit_prefix_ownership(scope)
        })?;
        // Memory is inspected by its actual selected owner in ProtocolSystem.
        crate::simulation::model::own_value(&self.over, scope)?;
        scope.vector(&self.initial_findings, |finding| {
            own_finding(finding, scope)
        })
    }
}

#[implements("FR-895-AC-54")]
fn own_finding(
    value: &ModelFinding,
    scope: &crate::simulation::model::OwnershipScope<'_>,
) -> Result<(), crate::simulation::model::ModelKeyError> {
    use crate::simulation::model::{own_clause_outcome, own_reference, own_transition};
    scope.visit()?;
    match value {
        ModelFinding::WeakAccessShape(shape) => {
            scope.boxed()?;
            shape.admit_prefix_ownership(scope)
        }
        ModelFinding::WeakAccessDeferred { names, shape } => {
            scope.vector(names, |name| identity::own_location(name, scope))?;
            scope.boxed()?;
            shape.admit_prefix_ownership(scope)
        }
        ModelFinding::WeakAccessShared { location } => identity::own_location(location, scope),
        ModelFinding::InvariantViolated {
            clause,
            self_object,
            anchor,
        } => {
            scope.text(|| clause)?;
            own_reference(self_object, scope)?;
            scope.visit()?;
            scope.text(|| &anchor.name)
        }
        ModelFinding::InvariantUndetermined {
            clause,
            self_object,
            anchor,
            evaluation,
        } => {
            scope.text(|| clause)?;
            own_reference(self_object, scope)?;
            scope.visit()?;
            scope.text(|| &anchor.name)?;
            own_clause_outcome(evaluation, scope)
        }
        ModelFinding::ProtocolExpressionUndetermined { node, evaluation } => {
            scope.text(|| node)?;
            own_clause_outcome(evaluation, scope)
        }
        ModelFinding::ContractUndetermined {
            transition,
            candidate,
            clause,
            evaluation,
        } => {
            own_transition(transition, scope)?;
            if candidate.is_some() {
                scope.shared()?;
            }
            scope.text(|| clause)?;
            own_clause_outcome(evaluation, scope)
        }
    }
}

// Original protocol owner: all fields are borrowed before their row transfer.
impl<M: MemoryModel + 'static> ProtocolSystem<'_, M> {
    /// Admit the authentic state/optional transition's shallow logical ownership.
    ///
    /// This currently supports the actual selected Sc owner only. It does not
    /// encode memory, substitute a memory model, or inspect shared descendants.
    /// Physical engine, identity and retained-exploration policies are separate.
    #[implements("FR-895-AC-54", "FR-895-AC-59")]
    pub fn admit_prefix_ownership(
        &self,
        state: &ProtocolState<M>,
        transition: Option<&ProtocolTransition>,
        ctx: &EvalContext<'_>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        let scope = crate::simulation::model::OwnershipScope::new(ctx);
        scope.visit()?;
        let Some(memory) = (self.memory() as &dyn std::any::Any).downcast_ref::<Sc>() else {
            return Err(crate::simulation::model::ModelKeyError::Unsupported(
                "native prefix memory ownership",
            ));
        };
        state.admit_prefix_ownership(&scope)?;
        memory.admit_prefix_ownership(&scope)?;
        if let Some(transition) = transition {
            transition.admit_prefix_ownership(&scope)?;
        }
        Ok(())
    }
}

/// Each generated model state paired with each `over` value, in order.
struct ModelRoots<'s, 'a> {
    initial: crate::simulation::model::GeneratedInitial<'s, 'a>,
    current: Option<Rc<ModelSimState>>,
    index: u128,
    over: u128,
}

impl ModelRoots<'_, '_> {
    /// The next root under the bounds of `ctx`.
    #[implements("FR-126-AC-26")]
    fn pull(
        &mut self,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<(Rc<ModelSimState>, u128), ExpansionFailure>> {
        loop {
            if let Some(model) = &self.current {
                if self.index < self.over {
                    let index = self.index;
                    self.index += 1;
                    return Some(Ok((Rc::clone(model), index)));
                }
                self.current = None;
            }
            match self.initial.pull(ctx)? {
                Ok(model) => {
                    self.current = Some(Rc::new(model));
                    self.index = 0;
                }
                Err(stop) => return Some(Err(stop)),
            }
        }
    }
}

/// An initial stream that builds each state from the next model root.
struct RootStream<'s, 'a, F> {
    roots: ModelRoots<'s, 'a>,
    build: F,
}

impl<S, E, F> crate::simulation::explore::InitialStream<S, E> for RootStream<'_, '_, F>
where
    F: FnMut(
        Result<(Rc<ModelSimState>, u128), ExpansionFailure>,
        &mut EvalContext<'_>,
    ) -> Result<S, E>,
{
    fn next_with(&mut self, ctx: &mut EvalContext<'_>) -> Option<Result<S, E>> {
        let root = self.roots.pull(ctx)?;
        Some((self.build)(root, ctx))
    }
}

include!("protocol_tests.rs");
