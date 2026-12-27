// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-100: `fsl_replay::spine::run`, the spine `run` entry (ADR-011 §5).
//!
//! Compiles a `1-draft` program through the spine ([`super::compile`]) and
//! calls the one function the caller names through S6a
//! (`CheckedPackage::call`), with the arguments the caller supplies. This
//! module's public items name no `fsl_eval` path (FR-100-AC-8): the S6a
//! call itself, and the conversion of its `fsl_eval`-shaped result into the
//! `fsl_foundation`/`fsl_semantics`/`filament_exact` vocabulary below, are both
//! private to this module.
//!
//! FR-096 (PR #465/#469, #490) governs how a refused outcome
//! renders: a refusal with an FR-096 record renders its `code`, `cause`,
//! `fields` and `locus` -- every kernel refusal but `CheckedInvariant` has
//! one (`kernel_refusal_record`); a family
//! refusal with no record renders `code`/`cause` alone; `CheckedInvariant`
//! and a broken S6a invariant are internal failures ([`RunRefusal::Fault`]),
//! never a `refused` outcome.

use std::collections::BTreeMap;

use super::lifecycle::AdmittedModelsExt as _;
use crate::backends::ExecutionSupply;
pub(super) use crate::outcome::call_record::{CallIncomplete, CallLocus, CallRefusal};
use crate::outcome::label::kernel_undefined_reason;
use crate::spine::compile::CompileUnit;
use filament_eval::{FamilyOutcome, FamilyResult, SessionLimits, StopAtStep};
use filament_exact::{
    Cancel, CancelCause, Integer, Outcome, PhysicalStop, Refusal, SemanticStop, Stop, Value,
    ValueLimits, ValueType,
};
use filament_semantic_value::catalog::{CatalogCode, Category, InternalFault};
use filament_semantic_value::declaration::{EnvironmentError, EnvironmentFailure};
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_eval::execution::{
    execute, ExecuteLimits, ExecuteRequest, ExecuteSelection, PrepareLimits, SuppliedBackends,
};
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::diagnostic::{Locus, RefusalRecord};
use fsl_foundation::exec::Exec;
use fsl_foundation::node_wire::{clone_node_json, OwnedJson};
use fsl_foundation::source::Source;
use fsl_foundation::Code;
use fsl_package_base::CheckedPackage;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::normalize::{ModelRefusal, ModelRefusalCause};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::refusal::OfferedSelection;
use fsl_semantics::model::state::CompositeBounds;
use fsl_semantics::value::environment_stage::membership_failure_code;
use ix_trace_rs::implements;

use super::lifecycle as front_end;
use super::run_value::{unit_bound_defect, ArgumentDefect, Forms, ReadStop};
use super::{
    AdmittedModels, CheckedUnit, CompileRefusal, DependencyInput, EmittedUnit, ProfileCatalogInput,
    SpineLimits,
};
use fsl_foundation::SourceIdentity;

/// NFR-130, FR-255: the default `evaluation.live_occurrences` limit when a
/// request omits it.
pub const DEFAULT_LIVE_OCCURRENCES: u64 = 1_048_576;

/// One `{parameter, value}` argument of a [`Call`], keyed by the parameter's
/// declared name. File request adapters lower their canonical integer
/// assignments to this shared typed carrier before entering the spine.
#[derive(Debug)]
pub struct CallArgument {
    /// The parameter's declared name.
    pub parameter: String,
    /// The shared typed value.
    pub value: Value,
}

/// One `{parameter, value}` argument as the request wrote it: FR-650's run
/// value form, read against the parameter's declared type once the program
/// is checked.
#[derive(Clone, Debug)]
pub struct WireArgument {
    /// The parameter's declared name.
    pub parameter: String,
    /// A JSON integer in the signed 64-bit range, or a JSON object, owned at
    /// any nesting depth (FR-650).
    pub value: fsl_foundation::unique_json::Deep,
    /// A coordinator-owned population selection. Request decoding never
    /// populates this field; it is admitted against the call's object world.
    pub selected_object: Option<fsl_semantics::model::observation::SelectedObject>,
}

/// A call's snapshot document, as the command path admitted its bytes, and
/// the limits its admission runs under.
#[derive(Clone)]
pub struct CallSnapshot {
    /// The snapshot document.
    pub observation: super::SuppliedObservation,
    /// FR-106's admission limits.
    pub limits: fsl_semantics::model::observation::ObservationLimits,
    /// FR-153's caller-selected population-binding admission limits.
    pub admission_limits: fsl_semantics::model::population::PopulationAdmissionLimits,
    /// FR-1045's caller-selected correlation request, when present.
    pub relationship_selection: Option<serde_json::Value>,
    /// The original snapshot relationship extents, before identity stripping
    /// for ordinary FR-106 snapshot admission.
    pub relationship_extents: Option<serde_json::Value>,
    /// Navigation relationships in the selected package's admitted model
    /// views. Snapshot entries are checked against these after FR-106 admits
    /// the snapshot.
    pub relationship_navigation: Option<std::collections::BTreeSet<String>>,
}

impl std::fmt::Debug for CallSnapshot {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CallSnapshot")
            .field("reference", &self.observation.reference)
            .finish_non_exhaustive()
    }
}

/// The `call` member of a 1-draft native-run/1 request (FR-100 Inputs):
/// which function to call, its arguments, and the S6a accounting limits the
/// call runs under.
#[derive(Debug)]
pub struct Call {
    /// The called function's name: `.`-separated segments, each an
    /// identifier.
    pub function: String,
    /// The call's arguments, one per parameter, in any order.
    pub arguments: Vec<CallArgument>,
    /// The call's arguments as a request wrote them (FR-650); they bind with
    /// [`Self::arguments`], one per parameter.
    pub wire_arguments: Vec<WireArgument>,
    /// Read request arguments and write completed values in FR-181's
    /// canonical form. The public command boundary always selects this form.
    pub canonical_values: bool,
    /// FR-650 "Arguments": the one current snapshot whose object world a
    /// Reference or Population argument resolves against; `None` for a call
    /// with an empty object world.
    pub snapshot: Option<CallSnapshot>,
    /// The value limits every value of the call fits.
    pub accounting: ValueLimits,
    /// The byte bounds of the call's builder and pending storage owners
    /// (`storage.builder_bytes`, `storage.session_bytes`).
    pub storage: filament_eval::StorageLimits,
    /// FR-277: the caller's supplied-value helper ceilings. An omitted
    /// ceiling is its published default.
    pub supplied: filament_semantic_value::supplied_stop::SuppliedLimits,
    /// FR-296: the execution backend that runs the call, `Interpreter` by
    /// default. A backend the caller did not supply refuses; no other
    /// backend runs in its place.
    pub backend: filament_eval::ExecutionBackendChoice,
    /// FR-640, FR-100: the clock configurations of the program's
    /// clock-bearing declarations by clock name; empty when the request
    /// supplied none.
    pub clocks: super::RequestClocks,
    /// NFR-130: the call's `evaluation.live_occurrences` limit, the frames
    /// in progress and their bound argument values the evaluation may hold at
    /// once. It is not an accounting counter.
    pub live_occurrences: u64,
}

impl Call {
    /// A call on the interpreter, the default backend (FR-296).
    #[must_use]
    pub fn new(
        function: String,
        arguments: Vec<CallArgument>,
        accounting: ValueLimits,
        supplied: filament_semantic_value::supplied_stop::SuppliedLimits,
    ) -> Self {
        Self {
            function,
            arguments,
            wire_arguments: Vec::new(),
            canonical_values: false,
            snapshot: None,
            accounting,
            storage: filament_eval::StorageLimits::default(),
            supplied,
            backend: filament_eval::ExecutionBackendChoice::default(),
            clocks: super::RequestClocks::default(),
            live_occurrences: DEFAULT_LIVE_OCCURRENCES,
        }
    }
}

/// A value [`run`] completed. [`run`] refuses `unknown_required_feature`
/// before any call for a function whose declared result has no run value form
/// (FR-650).
#[derive(Debug)]
pub enum CallValue {
    /// `{"kind": "boolean", "value": ...}`.
    Boolean(bool),
    /// `{"kind": "integer", "decimal": ...}` (FR-038's canonical decimal
    /// spelling, rendered under the caller's bounds).
    Integer(Integer),
    /// An admitted model reference, retaining its exact identity triple.
    Reference(filament_exact::ObjectReference),
    /// Any other kind, in FR-650's run value form.
    Written(OwnedJson),
}

impl CallValue {
    /// The value in FR-650's run value form. An integer is spelled under
    /// `bounds`, its text reserved in `storage`; a stop is returned, never
    /// a truncated spelling.
    pub fn form(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<serde_json::Value, Stop> {
        Ok(match self {
            Self::Boolean(value) => serde_json::json!({"boolean": value}),
            Self::Integer(value) => {
                serde_json::json!({"integer": value.to_decimal_text(bounds, storage)?.as_str()})
            }
            Self::Reference(reference) => super::run_value::reference_form(reference),
            Self::Written(form) => clone_node_json(form.as_json()),
        })
    }
}

/// FR-100's outcome mapping (ADR-013 O-16), for every category
/// `fsl_replay::spine::run` returns as `Ok`. `CheckedInvariant` and a broken
/// S6a invariant are never carried here (see [`RunRefusal::Fault`]).
#[derive(Debug)]
pub enum CallOutcome {
    /// `Outcome::Completed(v)`: `completed`, exit 0.
    Completed(CallValue),
    /// `refused`, one of the refusal table's three rows, exit by the
    /// mapping's own rule.
    Refused(CallRefusal),
    /// `Outcome::Undefined(u)` (kebab case) or `FamilyResult::Undefined(u)`
    /// (the catalog's own `UndefinedReason` spelling): `undefined`, exit 10.
    Undefined {
        /// The reason's tabled spelling.
        reason: &'static str,
        /// The expression location retained by the evaluator, when present.
        location: Option<Location>,
    },
    /// `Outcome::Incomplete(i)`: `incomplete`, exit 22.
    Incomplete(CallIncomplete),
    /// A semantic family result was incomplete independently of the meter.
    FamilyIncomplete(fsl_foundation::semantic_incomplete::SemanticIncomplete),
    /// FR-1045: relationship admission was incomplete, retaining the exact
    /// resolver reason documents and carrying no call value.
    RelationshipIncomplete(Vec<serde_json::Value>),
    /// FR-1045: relationship admission exceeded one of its named limits.
    RelationshipLimit(&'static str),
}

/// Execution metadata beside the backend-neutral call outcome.
#[derive(Debug)]
pub struct CallExecution {
    /// The backend actually entered, absent when admission ended the call.
    pub backend: Option<filament_eval::ExecutionBackendChoice>,
    /// The original call outcome, without execution metadata.
    pub outcome: CallOutcome,
}

impl CallOutcome {
    /// The outcome's ADR-013 O-16 category as `run` reports it (FR-100): a
    /// completed call is a success whatever value it completes. A clause
    /// run reads a `false` completion as a violation itself.
    pub fn category(&self) -> Category {
        match self {
            Self::Completed(_) => Category::Success,
            Self::Refused(refusal) => refusal.category(),
            Self::Undefined { .. } => Category::Undefined,
            Self::Incomplete(_)
            | Self::FamilyIncomplete(_)
            | Self::RelationshipIncomplete(_)
            | Self::RelationshipLimit(_) => Category::Incomplete,
        }
    }
}

/// Why a called function's result has no run value (FR-650).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnsupportedResultReason {
    /// The declared result type has no run value form on any route.
    NoRunValueForm,
    /// The compiled package records no exact run value type for the
    /// declared result type, so a run from that package cannot return it.
    PackageResultType,
    /// The result depends on a source record's identity from the handoff.
    MissingSourceRecordWitness,
}

impl std::fmt::Display for UnsupportedResultReason {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            Self::NoRunValueForm => "has no run value form",
            Self::PackageResultType => {
                "has a type the compiled package records no run value type for, \
                 so a run from the compiled package cannot return it"
            }
            Self::MissingSourceRecordWitness => {
                "needs the source-record identity witness (missing-source-record-witness) \
                 from the compiled package handoff. Select the package directory"
            }
        })
    }
}

/// Why [`run`] returned no outcome: a spine compile refusal, every
/// stage-`call` refusal FR-100 names, or an internal failure (a broken S6a
/// invariant, the kernel `CheckedInvariant` refusal, or a record's locus
/// naming no supplied source).
#[derive(Debug, thiserror::Error)]
pub enum RunRefusal {
    /// The original reference catalog admission or resource refusal.
    #[error(transparent)]
    ReferenceCatalog(Box<fsl_package_read::reference_catalog::ReferenceCatalogError>),
    /// The original admitted enum scope, identity or native resource refusal.
    #[error(transparent)]
    SourceEnum(Box<fsl_package_base::SourceEnumCatalogError>),
    /// An original shared reference admission, resource or cancellation result.
    #[error(transparent)]
    Reference(Box<crate::reference_codec::ReferenceCodecError>),
    /// The spine compile refused, at its own stage and cause code.
    #[error("{0}")]
    Compile(Box<CompileRefusal>),
    /// No never-before-issued replay run token remains available.
    #[error("run-token-exhausted: the process-wide replay run token space is exhausted")]
    RunTokenExhausted,
    /// `function` is empty, holds an empty segment or a non-identifier
    /// segment, has more than one segment, or names no function of the
    /// compiled package (`missing_declaration`).
    #[error("no function named {function} is declared")]
    MissingDeclaration {
        /// The request's `function` string.
        function: String,
    },
    /// The named function's declared result type has no run value form, or
    /// a compiled package's reader does not read it yet
    /// (`unknown_required_feature`, FR-650).
    #[error("the result of the function `{function}` {reason}")]
    UnsupportedResult {
        /// The request's `function` string.
        function: String,
        /// Why the result has no run value.
        reason: UnsupportedResultReason,
    },
    /// An argument names no parameter of the called function
    /// (`invalid_runtime_input`).
    #[error("no parameter is named {parameter}")]
    UnknownParameter {
        /// The argument's `parameter` string.
        parameter: String,
    },
    /// Two arguments name the same parameter (`invalid_runtime_input`).
    #[error("the parameter {parameter} is bound twice")]
    DuplicateArgument {
        /// The parameter name bound twice.
        parameter: String,
    },
    /// A parameter of the called function has no argument
    /// (`invalid_runtime_input`).
    #[error("the parameter {parameter} has no argument")]
    UnboundParameter {
        /// The unbound parameter's declared name.
        parameter: String,
    },
    /// An argument is not a value of its parameter's declared type, with the
    /// cause and the JSON pointer FR-650 names.
    #[error("the argument at position {position} is refused: {} at {:?}", .defect.cause, .defect.path)]
    Argument {
        /// The parameter's zero-based declared position.
        position: usize,
        /// The defect.
        defect: ArgumentDefect,
    },
    /// A parameter's declared type has no run value form
    /// (`unknown_required_feature`, FR-650).
    #[error("the parameter at position {position} has no run value form")]
    UnsupportedParameter {
        /// The parameter's zero-based declared position.
        position: usize,
    },
    /// An argument's value is not of its parameter's declared type, found
    /// either before the call or by S6a admission (`invalid_runtime_input`).
    #[error("the argument at position {position} is not a value of its parameter's declared type")]
    WrongValueKind {
        /// The parameter's zero-based declared position.
        position: usize,
    },
    /// A model-aware argument admission refusal retained from the owner API.
    #[error("the argument at position {position} was refused: {refusal:?}")]
    Admission {
        /// The parameter's zero-based declared position.
        position: usize,
        /// The owning model refusal.
        refusal: ModelRefusal,
    },
    /// An argument's membership in its parameter's declared type was not
    /// decided because the type environment could not reserve storage
    /// (`resource_exhausted`): never a wrong-value-kind refusal.
    #[error("the argument at position {position} was not decided because storage was unavailable")]
    Storage {
        /// The parameter's zero-based declared position.
        position: usize,
        /// The kernel's storage failure.
        failure: EnvironmentFailure,
    },
    /// The reference is absent from the complete admitted object world.
    #[error("the argument at position {position} names no admitted object")]
    DanglingReference {
        /// The parameter's zero-based declared position.
        position: usize,
    },
    /// An internal failure at S6a (FR-100 "Internal failure at S6a"): the
    /// kernel `CheckedInvariant` refusal, `CallFailure::Fault`, or a
    /// record's locus naming no supplied source. Category internal failure,
    /// exit 30.
    #[error("internal fault in {}: {}", .0.stage(), .0.invariant())]
    Fault(InternalFault),
    /// A record's locus names a source that the caller's `sources` does not
    /// hold, or whose bytes do not hold the region's span on UTF-8
    /// boundaries (FR-283 "Outputs"). A run over sources the spine compiled
    /// never reaches it; `monitor` takes `sources` as input and refuses with
    /// it.
    #[error("the source {reference:?} is not supplied for the region it is cited at{context}", context = .clause.as_ref().map(|name| format!(" in clause `{name}`")).unwrap_or_default())]
    SourceNotSupplied {
        /// The cited source's identity labels.
        reference: SourceIdentity,
        /// The selected temporal clause, when rendering one of its atoms.
        clause: Option<String>,
    },
    /// A snapshot relationship names no navigation declaration in the
    /// selected package, discovered after FR-106 snapshot admission.
    #[error("snapshot relationship at {member} is not declared by the selected package")]
    RelationshipRequest {
        /// The snapshot relationship JSON Pointer.
        member: String,
    },
    /// A bytes-only package projection needs an identity or equality witness
    /// that the selected package did not supply.
    #[error("the package cannot project this call: {}", .0.reason().name())]
    PackageProjection(fsl_package_read::reader_protocol_projection::UnsupportedView),
    /// The caller's [`Cancel`] stopped the run at one of its stages or at
    /// S6a (ADR-029 LC-3): category incomplete, exit 22, no call outcome.
    #[error("the run was cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// A value, storage or search bound stopped the run before it decided
    /// anything: category incomplete, no call outcome, never a verdict.
    #[error("the run stopped at a bound: {0:?}")]
    Stopped(Box<fsl_foundation::stop_record::StopRecord>),
    /// The original kernel stop when it has no portable bound or interruption record.
    #[error("the kernel stopped the run: {0:?}")]
    KernelStop(Stop),
    /// FR-277: the supplied-value admission phase stopped before the call, at
    /// a helper ceiling, on invalid input, on the original cancellation, on
    /// a failed reservation or on an unrepresentable size, with the phase
    /// context. No evaluation ran: zero meter consumption, no `FunctionCall`
    /// charge and no partial value. Not a declaration environment failure.
    #[error("supplied-value {phase} stopped before the call: {cause:?}", phase = .0.context.phase.as_str(), cause = .0.cause)]
    Supplied(Box<filament_semantic_value::supplied_stop::SuppliedStop>),
    /// FR-277: the admission walk reached a helper family FSV has not
    /// qualified, before that helper ran. Distinct from every other
    /// refusal: never invalid input, never a limit.
    #[error("supplied-value {phase} reached the unqualified {family:?} helper", phase = .0.context.phase.as_str(), family = .0.family)]
    UnsupportedHelper(Box<filament_semantic_value::supplied_stop::UnsupportedHelperStop>),
    /// FR-049-AC-2: the call's entry refused the caller's object environment
    /// against the package's declarations (an object of an undeclared type,
    /// or a missing, surplus or ill-typed attribute), before any charge. The
    /// record names the code, cause, object and attribute.
    #[error("the object environment is refused: {0:?}")]
    ObjectEnvironment(Box<filament_semantic_value::admission::AdmissionRecord>),
    /// A call's required population could not be bound because its caller's
    /// population-admission budget denied a charge.
    #[error("the population argument at position {position} was incomplete: {incomplete:?}")]
    PopulationIncomplete {
        /// The parameter's zero-based declared position.
        position: usize,
        /// The exact denied population-admission charge.
        incomplete: fsl_foundation::stop_record::StopRecord,
    },
    /// FR-296, FR-294: the chosen backend is not supplied, or did not
    /// prepare the entry. A required host resource denial is `environment_refused`.
    #[error(transparent)]
    Unsupported(filament_eval::UnsupportedEntry),
    /// FR-279, FR-294: `prepare` reached a `PrepareLimits` bound (category
    /// incomplete, `stage_limit_exceeded`).
    #[error(transparent)]
    PrepareLimit(filament_eval::PrepareLimitReached),
}

#[implements("FR-286-AC-45")]
fn prepare_setting(setting: filament_eval::PrepareSetting) -> fsl_foundation::Setting {
    match setting {
        filament_eval::PrepareSetting::CompileWorkUnits => {
            fsl_foundation::Setting::PrepareCompileSteps
        }
        filament_eval::PrepareSetting::CodeBytes => fsl_foundation::Setting::PrepareCodeBytes,
    }
}

impl RunRefusal {
    /// The stage FR-100's refusal table names: the wrapped compile
    /// refusal's own stage, or `call` for every refusal this module raises
    /// itself, including [`Self::Fault`] (the internal-failure envelope's
    /// own stage is `call`, FR-100). A cancel has no stage (FR-286: its
    /// `last_stage` is null whichever stage it stopped), so this is `None`
    /// for [`Self::Cancelled`]. An unavailable backend precedes every stage.
    #[implements("FR-404-AC-11", "FR-286-AC-45")]
    pub fn stage(&self) -> Option<&'static str> {
        if self.cancel_cause().is_some() {
            return None;
        }
        Some(match self {
            Self::Reference(_) | Self::ReferenceCatalog(_) | Self::SourceEnum(_) => "call",
            Self::Compile(refusal) => refusal.stage().as_str(),
            Self::RunTokenExhausted => "call",
            Self::MissingDeclaration { .. }
            | Self::UnsupportedResult { .. }
            | Self::UnknownParameter { .. }
            | Self::DuplicateArgument { .. }
            | Self::UnboundParameter { .. }
            | Self::Argument { .. }
            | Self::UnsupportedParameter { .. }
            | Self::WrongValueKind { .. }
            | Self::Admission { .. }
            | Self::Storage { .. }
            | Self::DanglingReference { .. }
            | Self::Supplied(_)
            | Self::UnsupportedHelper(_)
            | Self::ObjectEnvironment(_)
            | Self::PopulationIncomplete { .. }
            | Self::PrepareLimit(_)
            | Self::KernelStop(_)
            | Self::PackageProjection(_)
            | Self::SourceNotSupplied { .. }
            | Self::Fault(_) => "call",
            Self::Unsupported(entry) => match entry.cause {
                filament_eval::UnsupportedCause::NotSupplied => return None,
                filament_eval::UnsupportedCause::Untranslatable { .. }
                | filament_eval::UnsupportedCause::EnvironmentRefused(_) => "call",
            },
            Self::RelationshipRequest { .. } => "request",
            Self::Cancelled(_) | Self::Stopped(_) => return None,
        })
    }

    /// The original cancellation cause, whether the handle stopped a stage,
    /// the call, or a supplied-value phase.
    #[implements("FR-404-AC-11")]
    pub fn cancel_cause(&self) -> Option<CancelCause> {
        match self {
            Self::ReferenceCatalog(_) | Self::SourceEnum(_) => None,
            Self::Reference(error) => super::run_value::reference_cancel_cause(error),
            Self::Cancelled(cause) => Some(*cause),
            Self::KernelStop(Stop::Cancelled { cause }) => Some(*cause),
            Self::Stopped(_) | Self::KernelStop(_) => None,
            Self::Supplied(stop) => match stop.cause {
                filament_semantic_value::supplied_stop::SuppliedCause::Cancelled(cause) => {
                    Some(cause)
                }
                filament_semantic_value::supplied_stop::SuppliedCause::Limit(_)
                | filament_semantic_value::supplied_stop::SuppliedCause::Input { .. }
                | filament_semantic_value::supplied_stop::SuppliedCause::Storage(_)
                | filament_semantic_value::supplied_stop::SuppliedCause::Capacity(_) => None,
            },
            Self::Compile(_)
            | Self::RunTokenExhausted
            | Self::MissingDeclaration { .. }
            | Self::UnsupportedResult { .. }
            | Self::UnknownParameter { .. }
            | Self::DuplicateArgument { .. }
            | Self::UnboundParameter { .. }
            | Self::Argument { .. }
            | Self::UnsupportedParameter { .. }
            | Self::WrongValueKind { .. }
            | Self::Admission { .. }
            | Self::Storage { .. }
            | Self::DanglingReference { .. }
            | Self::UnsupportedHelper(_)
            | Self::ObjectEnvironment(_)
            | Self::PopulationIncomplete { .. }
            | Self::Unsupported(_)
            | Self::PrepareLimit(_)
            | Self::SourceNotSupplied { .. }
            | Self::RelationshipRequest { .. }
            | Self::PackageProjection(_)
            | Self::Fault(_) => None,
        }
    }

    /// The execution diagnostic shared by the command envelope and the outcome.
    #[implements("FR-286-AC-45")]
    pub fn execution_cause(&self) -> Option<&'static str> {
        match self {
            Self::Unsupported(entry) => Some(entry.catalog_code().cause()),
            Self::PrepareLimit(limit) => {
                Some(prepare_setting(limit.setting).kind().catalog_cause())
            }
            Self::KernelStop(stop) => {
                Some(fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).1)
            }
            _ => self.cancel_cause().map(|cause| match cause {
                CancelCause::Requested => "requested",
                CancelCause::Deadline => "deadline",
            }),
        }
    }

    /// The catalog code. For [`Self::Fault`] this is always
    /// `runtime_invariant`.
    #[implements("FR-404-AC-11", "FR-286-AC-45")]
    pub fn code(&self) -> Code {
        match self {
            Self::ReferenceCatalog(error) => super::run_value::catalog_error_code(error),
            Self::SourceEnum(error) => match error.as_ref() {
                fsl_package_base::SourceEnumCatalogError::Native(error) => match error.code() {
                    fsl_package_base::NativeRowErrorCode::Stopped => {
                        error.stop().map_or(Code::RuntimeInvariant, |stop| {
                            fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).0
                        })
                    }
                    fsl_package_base::NativeRowErrorCode::IncompleteEnum => Code::InvalidPackage,
                },
                fsl_package_base::SourceEnumCatalogError::Allocation => Code::StageLimitExceeded,
                fsl_package_base::SourceEnumCatalogError::UnsupportedSourceScope(_)
                | fsl_package_base::SourceEnumCatalogError::MissingNativePermission => {
                    Code::UnknownRequiredFeature
                }
                fsl_package_base::SourceEnumCatalogError::MissingIdentityWitness
                | fsl_package_base::SourceEnumCatalogError::InvalidJoinedInvariant { .. }
                | fsl_package_base::SourceEnumCatalogError::ConflictingMember { .. } => {
                    Code::InvalidPackage
                }
            },
            Self::Reference(error) => super::run_value::reference_error_code(error),
            Self::Compile(refusal) => refusal.code(),
            Self::RunTokenExhausted => Code::RunTokenExhausted,
            Self::RelationshipRequest { .. } => Code::InvalidRequest,
            Self::MissingDeclaration { .. } => Code::MissingDeclaration,
            Self::UnsupportedResult { .. } | Self::UnsupportedParameter { .. } => {
                Code::UnknownRequiredFeature
            }
            Self::Argument { defect, .. } => defect.code,
            Self::UnknownParameter { .. }
            | Self::DuplicateArgument { .. }
            | Self::UnboundParameter { .. }
            | Self::WrongValueKind { .. } => Code::InvalidRuntimeInput,
            Self::Admission { refusal, .. } => refusal.code,
            Self::Storage { failure, .. } => {
                membership_failure_code(&EnvironmentError::Failure(failure.clone()))
            }
            Self::DanglingReference { .. } => Code::DanglingReference,
            Self::SourceNotSupplied { .. } => Code::InvalidRuntimeInput,
            Self::Fault(_) => Code::RuntimeInvariant,
            Self::Cancelled(_) => Code::Cancelled,
            Self::Stopped(_) => Code::ResourceExhausted,
            Self::KernelStop(stop) => {
                fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).0
            }
            Self::Supplied(stop) => fsl_eval::value::supplied_stop_code(stop),
            Self::UnsupportedHelper(_) => Code::UnsupportedConstruct,
            Self::Unsupported(entry) => match entry.cause {
                filament_eval::UnsupportedCause::NotSupplied
                | filament_eval::UnsupportedCause::Untranslatable { .. } => {
                    Code::UnimplementedCapability
                }
                filament_eval::UnsupportedCause::EnvironmentRefused(_) => Code::EnvironmentRefused,
            },
            Self::PackageProjection(_) => Code::UnknownRequiredFeature,
            Self::PrepareLimit(_) => Code::StageLimitExceeded,
            Self::ObjectEnvironment(record) => {
                Code::from_code(record.catalog.code()).unwrap_or(Code::InvalidRuntimeInput)
            }
            Self::PopulationIncomplete { incomplete, .. } => {
                fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(incomplete).0
            }
        }
    }

    /// FR-285: the refusal's ADR-013 O-16 category, read from its code;
    /// [`Self::Fault`] is an internal failure.
    #[implements("FR-404-AC-11")]
    pub fn category(&self) -> Category {
        self.code().category()
    }

    /// FR-286 "Diagnostic details" and FR-100's refusal table: the one closed
    /// object that locates this refusal inside the request and the call, or
    /// `None` for a refusal whose row has none. The command-error envelope and
    /// the outcome diagnostic carry this same object.
    #[implements("FR-404-AC-11", "FR-286-AC-45")]
    #[must_use]
    pub fn details(&self) -> Option<serde_json::Map<String, serde_json::Value>> {
        use serde_json::{json, Value};
        let object = |value: Value| match value {
            Value::Object(members) => Some(members),
            _ => None,
        };
        match self {
            Self::ObjectEnvironment(record)
                if record.catalog == fsl_foundation::diagnostic::ALLOCATION_FAILED =>
            {
                Some(
                    record
                        .fields
                        .iter()
                        .map(|(name, value)| ((*name).to_owned(), Value::String(value.clone())))
                        .collect(),
                )
            }
            Self::ReferenceCatalog(_) => None,
            Self::SourceEnum(error) => match error.as_ref() {
                fsl_package_base::SourceEnumCatalogError::UnsupportedSourceScope(scope) => {
                    object(json!({
                        "declaration": scope.declaration(),
                        "qualified_declaration": scope.qualified_declaration(),
                    }))
                }
                fsl_package_base::SourceEnumCatalogError::Native(error) => object(json!({
                    "code": error.code().as_str(),
                    "locus": error.locus().map(|locus| format!("{locus:?}")),
                })),
                fsl_package_base::SourceEnumCatalogError::Allocation
                | fsl_package_base::SourceEnumCatalogError::InvalidJoinedInvariant { .. }
                | fsl_package_base::SourceEnumCatalogError::ConflictingMember { .. }
                | fsl_package_base::SourceEnumCatalogError::MissingNativePermission
                | fsl_package_base::SourceEnumCatalogError::MissingIdentityWitness => None,
            },
            Self::Reference(error) => {
                let mut fields = json!({"path": super::run_value::reference_error_pointer(error)});
                if let Some((helper, tracking)) = super::run_value::reference_helper_details(error)
                {
                    fields["helper"] = json!(helper);
                    fields["tracking"] = json!(tracking);
                }
                object(fields)
            }
            Self::RelationshipRequest { member } => object(json!({"path": member})),
            Self::PackageProjection(view) => {
                let mut details = json!({
                    "package": view.package(),
                    "reason": view.reason().name(),
                });
                if let Some(key) = view.locus().key() {
                    // No caller bounds reach `details`: the fixed diagnostic
                    // spelling limits apply, with a fixed phrase past them.
                    let (bounds, storage) = crate::shared_wire::serde_context();
                    details["node"] = json!(key.to_identity_text(bounds, storage).map_or_else(
                        |_| "<a value beyond the diagnostic spelling limits>".to_owned(),
                        |text| text.as_str().to_owned(),
                    ));
                }
                object(details)
            }
            Self::MissingDeclaration { function } | Self::UnsupportedResult { function, .. } => {
                object(json!({"function": function}))
            }
            Self::UnknownParameter { parameter }
            | Self::DuplicateArgument { parameter }
            | Self::UnboundParameter { parameter } => object(json!({"parameter": parameter})),
            Self::Argument { position, defect } => {
                let mut details = json!({"position": position, "path": defect.path});
                if let Some(violated) = &defect.unit_bound {
                    details["constraint"] = json!(violated.constraint);
                    details["keyword"] = json!(violated.keyword);
                    details["bound"] = json!(violated.bound);
                }
                object(details)
            }
            Self::UnsupportedParameter { position }
            | Self::WrongValueKind { position }
            | Self::DanglingReference { position }
            | Self::Storage { position, .. } => object(json!({"position": position})),
            Self::PopulationIncomplete {
                position,
                incomplete,
            } => {
                let mut fields =
                    fsl_replay_base::outcome::front_end_refusal::limit_record_fields(incomplete)?;
                fields.insert("position", position.to_string());
                object(json!(fields))
            }
            Self::Admission { position, refusal } => match &refusal.cause {
                ModelRefusalCause::ForeignUniverse {
                    actual, expected, ..
                } => object(json!({
                    "position": position,
                    "required": super::node_key_form(expected.root_type()),
                    "supplied": super::node_key_form(actual),
                })),
                ModelRefusalCause::ForeignModelSelection { actual, expected } => {
                    let expected = json!({"identity": expected.identity});
                    match actual {
                        OfferedSelection::Document(identity) => object(json!({
                            "position": position,
                            "model_identity": identity,
                            "expected": expected,
                        })),
                        OfferedSelection::Population(population) => object(json!({
                            "position": position,
                            "population": {"package": population.package, "node": population.node},
                            "expected": expected,
                        })),
                    }
                }
                ModelRefusalCause::ForeignType { member, type_name } => object(json!({
                    "position": position,
                    "member": member,
                    "type": {"package": type_name.package, "node": type_name.node},
                })),
                _ => object(json!({"position": position})),
            },
            Self::Supplied(stop) => stop
                .context
                .parameter
                .and_then(|position| object(json!({"position": position}))),
            Self::UnsupportedHelper(stop) => stop
                .context
                .parameter
                .and_then(|position| object(json!({"position": position}))),
            Self::Fault(fault) => object(json!({
                "stage": fault.stage(),
                "invariant": fault.invariant(),
            })),
            Self::SourceNotSupplied { .. } => object(json!({"field": "sources"})),
            Self::PrepareLimit(limit) => object(json!({
                "kind": prepare_setting(limit.setting).kind().catalog_cause(),
                "bound": limit.bound.to_string(),
                "actual": limit.actual.to_string(),
                "setting": limit.setting.name(),
            })),
            Self::Unsupported(entry) => {
                let payload = entry.payload();
                let mut details = json!({"backend": payload.backend});
                match &entry.cause {
                    filament_eval::UnsupportedCause::NotSupplied => {}
                    filament_eval::UnsupportedCause::Untranslatable { location, .. } => {
                        details["construct"] = json!(payload.construct);
                        details["construct_name"] = json!(untranslatable_construct_name(entry));
                        details["location"] = match location {
                            filament_eval::UntranslatableLocation::Expression(location) => {
                                fsl_replay_base::result::expression_location_json(location)
                            }
                            filament_eval::UntranslatableLocation::FunctionParameter {
                                function,
                                slot,
                            } => {
                                let mut location = serde_json::Map::new();
                                location.insert(
                                    "kind".to_owned(),
                                    json!("function-parameter"),
                                );
                                location.insert(
                                    "function".to_owned(),
                                    super::identity_form::node_form(function.view()),
                                );
                                location.insert("slot".to_owned(), json!(slot));
                                serde_json::Value::Object(location)
                            }
                        };
                    }
                    filament_eval::UnsupportedCause::EnvironmentRefused(
                        filament_eval::EnvironmentRefusal::ExecutableMemoryRefused,
                    ) => details["resource"] = json!("executable-memory"),
                }
                object(details)
            }
            Self::Compile(_)
            | Self::RunTokenExhausted
            | Self::ObjectEnvironment(_)
            | Self::Cancelled(_)
            | Self::Stopped(_)
            | Self::KernelStop(_) => None,
        }
    }
}

/// Internal operations on [`RunRefusal`] used by higher replay layers.
#[doc(hidden)]
pub trait RunRefusalExt: Sized {
    fn source_enum_cause(error: &fsl_package_base::SourceEnumCatalogError) -> Option<&'static str>;
    fn catalog_cause(
        error: &fsl_package_read::reference_catalog::ReferenceCatalogError,
    ) -> Option<&'static str>;
    fn reference_cause(error: &crate::reference_codec::ReferenceCodecError)
        -> Option<&'static str>;
}

impl RunRefusalExt for RunRefusal {
    fn source_enum_cause(error: &fsl_package_base::SourceEnumCatalogError) -> Option<&'static str> {
        use fsl_package_base::SourceEnumCatalogError;
        Some(match error {
            SourceEnumCatalogError::Native(error) => error.code().as_str(),
            SourceEnumCatalogError::Allocation => "allocation",
            SourceEnumCatalogError::InvalidJoinedInvariant { .. } => "invalid-joined-enum",
            SourceEnumCatalogError::ConflictingMember { .. } => "conflicting-enum-member",
            SourceEnumCatalogError::UnsupportedSourceScope(_) => "unsupported-source-enum-scope",
            SourceEnumCatalogError::MissingNativePermission => "missing-native-permission",
            SourceEnumCatalogError::MissingIdentityWitness => "missing-enum-identity-witness",
        })
    }
    fn catalog_cause(
        error: &fsl_package_read::reference_catalog::ReferenceCatalogError,
    ) -> Option<&'static str> {
        super::run_value::catalog_error_cause(error)
    }
    fn reference_cause(
        error: &crate::reference_codec::ReferenceCodecError,
    ) -> Option<&'static str> {
        super::run_value::reference_error_cause(error)
    }
}

/// What one spine run reads: the source unit, the admitted inputs, the call,
/// its object context and the caller's cancel handle (FR-100), and the
/// caller's optional selections.
#[derive(Clone)]
pub struct RunRequest<'a> {
    /// The program: its source identity, package manifest name, displayed
    /// path and bytes.
    pub unit: CompileUnit<'a>,
    /// The admitted domain packages.
    pub packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// The supplied library dependencies.
    pub dependencies: &'a DependencyInput,
    /// The spine's stage limits.
    pub limits: SpineLimits,
    /// The named function, its arguments and accounting limits.
    pub call: &'a Call,
    /// The call's object context.
    pub objects: &'a ObjectEnvironment,
    /// The caller's handle (ADR-029: every operation takes one): a cancel
    /// stops the run at its next charge, whichever stage it is in, as
    /// [`RunRefusal::Cancelled`].
    pub cancel: &'a Cancel,
    /// The caller-selected integer-division law for `div` and `rem`
    /// (FR-767). It must agree with a law in the source header; with `None`
    /// only the header can select one, and a unit using either operator
    /// without a selection is refused.
    pub integer_division: Option<crate::AdmittedIntegerDivision>,
    /// Request-supplied extension definitions, available while the program
    /// is parsed and checked.
    pub profile_catalog: Option<ProfileCatalogInput<'a>>,
    /// The caller's execution backends (FR-296); `None` supplies only the
    /// interpreter.
    pub execution: Option<ExecutionSupply<'a>>,
}

impl<'a> RunRequest<'a> {
    /// A run with no division law, extension catalog or supplied backend.
    pub fn new(
        unit: CompileUnit<'a>,
        packages: &'a fsl_semantics::model::intake::ModelPackageInput,
        dependencies: &'a DependencyInput,
        limits: SpineLimits,
        call: &'a Call,
        objects: &'a ObjectEnvironment,
        cancel: &'a Cancel,
    ) -> Self {
        Self {
            unit,
            packages,
            dependencies,
            limits,
            call,
            objects,
            cancel,
            integer_division: None,
            profile_catalog: None,
            execution: None,
        }
    }
}

/// Compile the request's unit through the spine and call the call's named
/// function with its arguments, under the call's accounting limits. Returns
/// the call's outcome (FR-100).
///
/// A supplied backend runs the call `call.backend` names; a backend that is
/// not supplied refuses before any stage as [`RunRefusal::Unsupported`].
#[implements("FR-640-AC-2", "FR-296-AC-4", "FR-100-AC-27")]
pub fn run<W: super::SourceWriter>(
    request: RunRequest<'_>,
) -> Result<CallExecution, Box<RunRefusal>> {
    match run_reading_with_policy::<W, _>(
        request,
        CallEmissionPolicy::Complete,
        |_, _, _, _| Ok(()),
    ) {
        Ok((outcome, ())) => Ok(outcome),
        Err(refusal) => match checked_call_value_stop(&refusal) {
            Some(incomplete) => Ok(CallExecution {
                backend: None,
                outcome: CallOutcome::Incomplete(incomplete),
            }),
            None => Err(refusal),
        },
    }
}

/// Run a call using the caller's route bounds and shared storage owner.
///
/// `exec` is the one context the caller created for this request. Its bounds
/// (value limits and cancellation handle) replace `request.call.accounting`,
/// `request.call.storage` and `request.cancel`, and every storage charge goes
/// to its storage ledger, so the caller can project the outcome against the
/// same ledger afterwards. No second owner is created.
///
/// A stop reaches the caller in one of three forms, so handle all of them:
///
/// - `Ok` with [`CallOutcome::Incomplete`]: a value bound, or a storage bound
///   met during source preparation or evaluation. A record from the evaluator
///   carries its call stack and build-specific step count.
/// - `Err` with [`RunRefusal::Stopped`] and a record: a storage bound met while
///   admitting arguments or projecting the result.
/// - `Err` with [`RunRefusal::Cancelled`] and no record: the handle was
///   cancelled or its deadline passed. The interpreter reports a cancellation
///   during evaluation this way (FR-100-AC-12); a compiled backend that
///   observes it may return an `Incomplete` record instead.
#[implements("FR-100-AC-27", "FR-255-AC-1")]
pub fn run_with_exec<W: super::SourceWriter>(
    request: RunRequest<'_>,
    exec: &Exec<'_>,
) -> Result<CallExecution, Box<RunRefusal>> {
    run_on_caller_exec::<W>(
        request,
        CallerRoute {
            exec,
            stop_at: None,
        },
    )
}

/// [`run_with_exec`], stopping before the evaluator dispatch `stop_at` names
/// with cause `stop_at.cause` (the local `--stop-at-step N` diagnostic).
///
/// The injected stop is an [`CallOutcome::Incomplete`] record. It is not a real
/// cancellation: that one returns [`RunRefusal::Cancelled`] with no record on
/// the interpreter. Every other stop takes one of [`run_with_exec`]'s forms.
/// Repeating the same step under the same build, input and bounds reproduces
/// the same stopped record; a step past the last dispatch never stops the run.
/// The caller's cancellation handle is not touched. The step count is
/// diagnostic only and must not feed a verdict, identity or comparison across
/// builds. The call route is single-threaded, so the step number is stable.
#[implements("FR-277-AC-17")]
pub fn run_with_stop_at_step<W: super::SourceWriter>(
    request: RunRequest<'_>,
    exec: &Exec<'_>,
    stop_at: StopAtStep,
) -> Result<CallExecution, Box<RunRefusal>> {
    run_on_caller_exec::<W>(
        request,
        CallerRoute {
            exec,
            stop_at: Some(stop_at),
        },
    )
}

/// The caller's request-owned context, and the diagnostic stop it asked for.
#[derive(Clone, Copy)]
struct CallerRoute<'a, 'b> {
    exec: &'a Exec<'b>,
    stop_at: Option<StopAtStep>,
}

fn run_on_caller_exec<W: super::SourceWriter>(
    request: RunRequest<'_>,
    caller: CallerRoute<'_, '_>,
) -> Result<CallExecution, Box<RunRefusal>> {
    match run_reading_with_owner_and_policy::<W, _>(
        request,
        Some(caller),
        CallEmissionPolicy::Complete,
        true,
        |_, _, _, _| Ok(()),
    )
    .and_then(evaluated)
    {
        Ok((outcome, ())) => Ok(outcome),
        Err(refusal) => match checked_call_value_stop(&refusal)
            .or_else(|| caller_storage_stop(&refusal, caller.exec))
        {
            Some(incomplete) => Ok(CallExecution {
                backend: None,
                outcome: CallOutcome::Incomplete(incomplete),
            }),
            None => Err(refusal),
        },
    }
}

/// Source preparation reserves from the caller's storage ledger. Report a
/// stop at it as the incomplete result naming that ledger's setting.
#[implements("FR-255-AC-1", "FR-286-AC-5")]
fn caller_storage_stop(refusal: &RunRefusal, exec: &Exec<'_>) -> Option<CallIncomplete> {
    let (stop, location) = preparation_stop(refusal)?;
    if !matches!(stop, Stop::Physical(PhysicalStop::WorkspaceLimit { .. })) {
        return None;
    }
    let record = exec.stop_record(stop.clone()).ok()?;
    Some(CallIncomplete {
        stop: *record,
        location: location.cloned(),
    })
}

/// The kernel stop a refusal of source preparation carries, with where it
/// arose when the checker knows.
fn preparation_stop(refusal: &RunRefusal) -> Option<(&Stop, Option<&Location>)> {
    use fsl_semantics::check::{AssemblyCause, CheckCause};

    Some(match refusal {
        RunRefusal::KernelStop(stop) => (stop, None),
        RunRefusal::Compile(compile) => match compile.as_ref() {
            CompileRefusal::Assembly { refusal } => {
                let AssemblyCause::Stopped(stop) = &refusal.pairs().first().first().cause else {
                    return None;
                };
                (stop, None)
            }
            CompileRefusal::Check { refusals } => {
                let primary = &refusals.head().refusal;
                let CheckCause::Stopped(stop) = primary.cause.unwrapped() else {
                    return None;
                };
                (stop, Some(&primary.location))
            }
            CompileRefusal::Emit(fsl_package_base::EmitRefusal::Stopped(stop), _) => {
                (stop.as_ref(), None)
            }
            _ => return None,
        },
        _ => return None,
    })
}

/// Source preparation uses the call's value bounds. Report its value stops
/// with the same incomplete result as a bound reached during evaluation.
#[implements("FR-255-AC-7", "FR-286-AC-5")]
fn checked_call_value_stop(refusal: &RunRefusal) -> Option<CallIncomplete> {
    use filament_exact::LimitKind;
    use fsl_foundation::stop_record::{limit_setting, StopCause, StopNeeded, StopRecord, StopUnit};

    let (stop, location) = preparation_stop(refusal)?;
    let Stop::ValueLimit {
        limit,
        bound,
        needed,
    } = stop
    else {
        return None;
    };
    let cause = if *limit == LimitKind::LiveOccurrences {
        StopCause::LiveFrames
    } else {
        StopCause::ValueLimit
    };
    Some(CallIncomplete {
        stop: StopRecord {
            cause,
            setting: Some(limit_setting(*limit)),
            bound: Some(*bound),
            needed: Some(StopNeeded {
                amount: *needed,
                unit: StopUnit::of_limit(*limit),
            }),
            location: None,
            call_stack: Vec::new(),
            position: None,
            steps: None,
        },
        location: location.cloned(),
    })
}

/// [`run`] over one compile, and, once the call has run, `read` over the
/// compile's checked unit, emitted unit and admitted models (FR-395 "One
/// checked graph", FR-404 "One compile"): the value `read` returns comes from
/// the same compile as the call. A refusal before the call, including a cancel, returns
/// before `read` runs.
#[implements("FR-640-AC-2", "FR-100-AC-27")]
#[doc(hidden)]
pub fn run_reading<W: super::SourceWriter, T>(
    request: RunRequest<'_>,
    read: impl FnOnce(&CheckedUnit, &EmittedUnit, &AdmittedModels) -> Result<T, Box<RunRefusal>>,
) -> Result<(CallExecution, T), Box<RunRefusal>> {
    run_reading_with_policy::<W, _>(
        request,
        CallEmissionPolicy::Complete,
        |checked, emitted, models, _| {
            let emitted = emitted.ok_or_else(|| {
                Box::new(RunRefusal::Fault(InternalFault::new(
                    "call",
                    "complete-call-retains-emission",
                )))
            })?;
            read(checked, emitted, models)
        },
    )
}

/// Whether the caller needs a complete artifact before the source call.
#[derive(Clone, Copy)]
pub(crate) enum CallEmissionPolicy {
    Complete,
    Requirements,
}

#[implements("NFR-141-AC-10", "FR-621-AC-31", "FR-100-AC-27")]
pub(crate) fn run_reading_with_policy<W: super::SourceWriter, T>(
    request: RunRequest<'_>,
    emission_policy: CallEmissionPolicy,
    read: impl FnOnce(
        &CheckedUnit,
        Option<&EmittedUnit>,
        &AdmittedModels,
        &[fsl_package_base::TemporalClockSelection],
    ) -> Result<T, Box<RunRefusal>>,
) -> Result<(CallExecution, T), Box<RunRefusal>> {
    run_reading_with_owner_and_policy::<W, T>(request, None, emission_policy, true, read)
        .and_then(evaluated)
}

/// Compile `request`'s unit and hand it to `read` exactly as
/// [`run_reading_with_policy`] does, without evaluating the call.
#[implements("FR-961-AC-5")]
pub(crate) fn compile_reading_with_policy<W: super::SourceWriter, T>(
    request: RunRequest<'_>,
    emission_policy: CallEmissionPolicy,
    read: impl FnOnce(
        &CheckedUnit,
        Option<&EmittedUnit>,
        &AdmittedModels,
        &[fsl_package_base::TemporalClockSelection],
    ) -> Result<T, Box<RunRefusal>>,
) -> Result<T, Box<RunRefusal>> {
    run_reading_with_owner_and_policy::<W, T>(request, None, emission_policy, false, read)
        .map(|(_, read)| read)
}

/// The call of a run that was asked to evaluate it.
fn evaluated<T>(
    (call, read): (Option<CallExecution>, T),
) -> Result<(CallExecution, T), Box<RunRefusal>> {
    match call {
        Some(call) => Ok((call, read)),
        None => Err(Box::new(RunRefusal::Fault(InternalFault::new(
            "call",
            "evaluated-call-has-an-outcome",
        )))),
    }
}

fn run_reading_with_owner_and_policy<W: super::SourceWriter, T>(
    request: RunRequest<'_>,
    caller: Option<CallerRoute<'_, '_>>,
    emission_policy: CallEmissionPolicy,
    evaluate: bool,
    read: impl FnOnce(
        &CheckedUnit,
        Option<&EmittedUnit>,
        &AdmittedModels,
        &[fsl_package_base::TemporalClockSelection],
    ) -> Result<T, Box<RunRefusal>>,
) -> Result<(Option<CallExecution>, T), Box<RunRefusal>> {
    let RunRequest {
        unit:
            CompileUnit {
                source,
                package_name,
                path,
                bytes,
            },
        packages,
        dependencies,
        limits,
        call,
        objects,
        cancel,
        integer_division,
        profile_catalog,
        execution,
    } = request;
    let no_backends = SuppliedBackends::default();
    let default_prepare = PrepareLimits::default();
    let (backends, prepare) = match execution {
        Some(supply) => (supply.backends, supply.prepare),
        None => (&no_backends, &default_prepare),
    };
    let parser_context = fsl_cst::ParserContext::new();
    // FR-296: a backend the caller did not supply refuses before any stage.
    backends
        .member(call.backend)
        .map_err(|entry| Box::new(RunRefusal::Unsupported(entry)))?;
    let owned_bounds;
    let (bounds, cancel) = match caller {
        Some(caller) => (caller.exec.bounds(), caller.exec.bounds().cancel()),
        None => {
            owned_bounds = crate::route::route_bounds(call.accounting, cancel);
            (&owned_bounds, cancel)
        }
    };
    let mut ctx = match caller {
        Some(caller) => {
            let ctx = crate::route::route_ctx_with_owner(
                bounds,
                caller.exec.storage().budget().clone(),
                cancel,
            );
            match caller.stop_at {
                Some(stop_at) => ctx.stopping_at(stop_at),
                None => ctx,
            }
        }
        None => crate::route::route_ctx(bounds, call.storage),
    };
    let refusal = |failure| match failure {
        StageFailure::Cancelled(cause) => Box::new(RunRefusal::Cancelled(cause)),
        StageFailure::Stopped(stop) => Box::new(RunRefusal::KernelStop(stop)),
        other => match front_end::refusal_or_fault(other) {
            Ok(refusal) => Box::new(RunRefusal::Compile(refusal)),
            Err(front_end::FrontEndStop::Cancelled(cause)) => {
                Box::new(RunRefusal::Cancelled(cause))
            }
            Err(front_end::FrontEndStop::Kernel(stop)) => Box::new(RunRefusal::KernelStop(stop)),
            Err(front_end::FrontEndStop::Fault(fault)) => Box::new(RunRefusal::Fault(fault)),
        },
    };
    let parse_request = front_end::ParseRequest {
        source: &source,
        path,
        bytes,
    };
    let parsed = match profile_catalog {
        Some(catalog) => front_end::parse_selecting_extensions_context(
            &parse_request,
            catalog,
            limits.source,
            cancel,
            &parser_context,
        ),
        None => {
            front_end::parse_with_context(&parse_request, limits.source, cancel, &parser_context)
        }
    }
    .map_err(refusal)?
    .into_value();
    let models = front_end::select(&parsed, packages, limits.model, ctx.bounds(), ctx.builder())
        .map_err(refusal)?
        .into_value();
    let check_selections = super::request_check_selections::<W>(&call.clocks, &parsed);
    let checked = front_end::check::<W>(
        &parsed,
        super::UnitCheckOptions {
            integer_division,
            temporal_selections: &check_selections,
            clocks: Some(&call.clocks),
            ..super::UnitCheckOptions::new(
                package_name,
                &models,
                dependencies,
                limits,
                ctx.bounds(),
                ctx.builder(),
            )
        },
    )
    .map_err(refusal)?
    .into_value();
    let selections = match emission_policy {
        CallEmissionPolicy::Complete => {
            super::request_package_selections::<W>(&call.clocks, &checked, &[&parsed])
        }
        CallEmissionPolicy::Requirements => {
            super::request_available_package_selections::<W>(&call.clocks, &checked, &[&parsed])
        }
    }
    .map_err(|compile| Box::new(RunRefusal::Compile(compile)))?;
    let (emitted, unavailable) = match front_end::package_with_temporal_selections::<W>(
        &checked,
        &selections,
        limits.package,
        cancel,
    ) {
        Ok(emitted) => (Some(emitted.into_value()), None),
        Err(StageFailure::Refused(compile))
            if matches!(emission_policy, CallEmissionPolicy::Requirements)
                && matches!(
                    compile.as_ref(),
                    CompileRefusal::Emit(
                        fsl_package_base::EmitRefusal::MissingTemporalClockSelection { .. },
                        _
                    )
                ) =>
        {
            (None, Some(compile))
        }
        Err(failure) => return Err(refusal(failure)),
    };
    let artifact = match (emitted.as_ref(), unavailable) {
        (Some(emitted), _) => Ok(emitted),
        (None, Some(refusal)) => Err(refusal),
        (None, None) => {
            return Err(Box::new(RunRefusal::Fault(InternalFault::new(
                "call",
                "emission-or-original-refusal",
            ))))
        }
    };
    let outcome = if evaluate {
        Some(run_compiled_with_emission(
            &checked,
            &models,
            call,
            artifact,
            objects,
            backends,
            prepare,
            &mut ctx,
            caller.is_some(),
        )?)
    } else {
        None
    };
    let read = read(&checked, emitted.as_ref(), &models, &selections)?;
    Ok((outcome, read))
}

/// Run a call against one already compiled program, under the caller's
/// route context. The call gets fresh argument admission while reusing the
/// checked package, emitted package and admitted model set.
#[allow(clippy::too_many_arguments)]
#[implements("FR-640-AC-2", "FR-100-AC-27")]
#[doc(hidden)]
pub fn run_compiled(
    checked: &super::CheckedUnit,
    models: &super::AdmittedModels,
    call: &Call,
    emitted: &super::EmittedUnit,
    objects: &ObjectEnvironment,
    backends: &crate::spine_eval_api::SpineBackends<'_>,
    prepare: &crate::spine_eval_api::SpinePrepareLimits,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<CallExecution, Box<RunRefusal>> {
    run_compiled_with_emission(
        checked,
        models,
        call,
        Ok(emitted),
        objects,
        backends,
        prepare,
        ctx,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
#[ix_trace_rs::string_edge]
#[implements("FR-621-AC-31", "FR-100-AC-27")]
fn run_compiled_with_emission(
    checked: &super::CheckedUnit,
    models: &super::AdmittedModels,
    call: &Call,
    emitted: Result<&super::EmittedUnit, Box<CompileRefusal>>,
    objects: &ObjectEnvironment,
    backends: &SuppliedBackends<'_>,
    prepare: &PrepareLimits,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
    locate_stops: bool,
) -> Result<CallExecution, Box<RunRefusal>> {
    backends
        .member(call.backend)
        .map_err(|entry| Box::new(RunRefusal::Unsupported(entry)))?;
    let package = checked.package();
    let packages = models.packages();
    let model_limits = models.limits;
    let selected = select(package, &call.function, ctx.route())?;
    let admitted_world;
    let objects = match &call.snapshot {
        Some(snapshot) => {
            admitted_world =
                match admit_call_snapshot(package, packages, model_limits, snapshot, ctx.route()) {
                    Ok(objects) => objects,
                    Err(refusal) => {
                        if let (
                            Some(navigation),
                            Some(extents),
                            RunRefusal::ObjectEnvironment(record),
                        ) = (
                            snapshot.relationship_navigation.as_ref(),
                            snapshot.relationship_extents.as_ref(),
                            refusal.as_ref(),
                        ) {
                            if record.catalog.cause() == "wrong-role-mapping" {
                                if let Some(relationship) = record.fields.get("relationship") {
                                    if !navigation.contains(relationship) {
                                        if let Some(member) =
                                            super::relationships::snapshot_relationship_member(
                                                Some(extents),
                                                relationship,
                                            )
                                        {
                                            return Err(Box::new(
                                                RunRefusal::RelationshipRequest { member },
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                        return Err(refusal);
                    }
                };
            &admitted_world
        }
        None => objects,
    };
    if let Some(snapshot) = call.snapshot.as_ref() {
        if let Some(selection_value) = snapshot.relationship_selection.as_ref() {
            if let Some(navigation) = snapshot.relationship_navigation.as_ref() {
                if let Some(member) = super::relationships::unknown_snapshot_relationship(
                    snapshot.relationship_extents.as_ref(),
                    navigation,
                ) {
                    return Err(Box::new(RunRefusal::RelationshipRequest { member }));
                }
            }
            let selection = super::relationships::RelationshipSelection::read(selection_value)
                .map_err(|_| {
                    Box::new(RunRefusal::Fault(InternalFault::new(
                        "relationship-admission",
                        "preflighted-selection-remains-well-formed",
                    )))
                })?;
            if let Some(member) = super::relationships::invalid_snapshot_relationship_identity(
                snapshot.relationship_extents.as_ref(),
                &selection,
            ) {
                return Err(Box::new(RunRefusal::RelationshipRequest { member }));
            }
            let producer = selection.producer().clone();
            let emitted = emitted.map_err(|refusal| Box::new(RunRefusal::Compile(refusal)))?;
            let package_selection = relationship_package_selection(emitted)?;
            let admission = selection.admit(
                package_selection,
                snapshot.relationship_extents.as_ref(),
                objects,
            );
            if let Some(outcome) = relationship_call_outcome(admission, &producer) {
                return Ok(CallExecution {
                    backend: None,
                    outcome,
                });
            }
        }
    }
    with_admitted_call(
        package,
        models,
        call,
        &selected,
        objects,
        ctx,
        |forms, arguments, objects, supplied_run, ctx| {
            let cancel = ctx.borrow().bounds().cancel();
            let executed: fsl_eval::execution::Executed = {
                let mut execution_ctx = ctx.borrow_mut();
                execute(
                    package,
                    &ExecuteRequest {
                        selection: ExecuteSelection::Function {
                            name: selected.name.clone(),
                            arguments,
                            environment: objects.clone(),
                        },
                        backend: call.backend,
                    },
                    backends,
                    &ExecuteLimits {
                        prepare: *prepare,
                        session: SessionLimits {
                            live_occurrences: call.live_occurrences,
                            held: 0,
                            held_frames: 0,
                        },
                    },
                    &mut execution_ctx,
                    &mut supplied_run
                        .lock()
                        .expect("conversion and execution do not unwind"),
                    cancel,
                )
                .map_err(|failure| match failure {
                    filament_eval::CallFailure::Cancelled(cause) => {
                        Box::new(RunRefusal::Cancelled(cause))
                    }
                    other => convert_call_failure(other, execution_ctx.route()),
                })?
            };
            let backend = executed.backend;
            let evaluation = executed.evaluation;
            // FND-016: the unit's and every resolved library's source, reused
            // exactly as the check already read them (FR-100: a locus is resolved
            // over "the `Source` whose reference equals the region's reference").
            // Never re-read: a completed call must never turn into a fault because
            // of I/O that a second read of already-admitted bytes could raise.
            let mut sources = Vec::with_capacity(1 + checked.libraries().len());
            sources.push(checked.source().clone());
            sources.extend(checked.libraries().iter().cloned());
            // The evaluator's own record of where it stopped, read before the
            // evaluation is consumed by the outcome mapping.
            let located = locate_stops
                .then(|| ctx.borrow().portable_stop_of(&evaluation))
                .flatten();
            let mut outcome = match &evaluation.outcome {
                FamilyOutcome::Evaluated(Outcome::Completed(value))
                    if call.canonical_values
                        || !matches!(
                            value,
                            Value::Boolean(_) | Value::Integer(_) | Value::Reference(_)
                        ) =>
                {
                    match if call.canonical_values {
                        forms.write_canonical(value)
                    } else {
                        forms.write(value)
                    } {
                        Ok(form) => {
                            CallOutcome::Completed(CallValue::Written(OwnedJson::new(form)))
                        }
                        Err(super::run_value::WriteStop::NoForm) => {
                            return Err(Box::new(RunRefusal::UnsupportedResult {
                                function: call.function.clone(),
                                reason: UnsupportedResultReason::NoRunValueForm,
                            }));
                        }
                        Err(super::run_value::WriteStop::Fault(invariant)) => {
                            return Err(Box::new(RunRefusal::Fault(InternalFault::new(
                                "call", invariant,
                            ))));
                        }
                        Err(super::run_value::WriteStop::Refusal(refusal)) => return Err(refusal),
                    }
                }
                _ => convert_outcome(
                    evaluation,
                    package.checker_record(),
                    &sources,
                    ctx.borrow().route(),
                )?,
            };
            if let (CallOutcome::Incomplete(incomplete), Some(located)) = (&mut outcome, located) {
                incomplete.stop = *located;
            }
            Ok(CallExecution {
                backend: Some(backend),
                outcome,
            })
        },
    )
}

/// Run the snapshot clause's checked call. The admitted arguments and the
/// route context remain within the same operation through evaluation and
/// conversion.
#[doc(hidden)]
pub fn evaluate_snapshot_call(
    package: &CheckedPackage,
    models: &super::AdmittedModels,
    call: &Call,
    objects: &ObjectEnvironment,
    sources: &[Source],
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<CallOutcome, Box<RunRefusal>> {
    use fsl_eval::value::CheckedPackageEvaluation;

    let selected = select(package, &call.function, ctx.route())?;
    with_admitted_call(
        package,
        models,
        call,
        &selected,
        objects,
        ctx,
        |_, bound, objects, supplied, ctx| {
            let mut supplied = supplied.lock().map_err(|_| {
                Box::new(RunRefusal::Fault(InternalFault::new(
                    "call",
                    "supplied-run-poisoned",
                )))
            })?;
            let evaluation = {
                let mut execution_ctx = ctx.borrow_mut();
                package
                    .call_supplied(
                        &selected.name,
                        bound,
                        objects,
                        &mut execution_ctx,
                        &mut supplied,
                    )
                    .map_err(|failure| convert_call_failure(failure, execution_ctx.route()))?
            };
            convert_outcome(
                evaluation,
                package.checker_record(),
                sources,
                ctx.borrow().route(),
            )
        },
    )
}

/// The route context over `ctx`'s bounds and builder storage owner: the same
/// cancellation, value bounds and byte budget as `ctx`, held apart from it so
/// the call's argument forms stay borrowed while the evaluation borrows `ctx`
/// mutably. It opens no second budget.
pub(super) fn route_view<'b>(ctx: &fsl_eval::context::EvalContext<'b>) -> Exec<'b> {
    Exec::route_root(ctx.bounds(), ctx.route().storage().clone())
}

/// The evaluator context of one admitted call, shared between its canonical
/// writer and its evaluation. The two never run at once.
type CallContext<'r, 'b> = std::cell::RefCell<&'r mut fsl_eval::context::EvalContext<'b>>;

/// Admit a checked call's arguments under their actual model owners and one
/// supplied-value run, then let the caller execute before choosing a wire form.
#[allow(clippy::too_many_arguments)]
fn with_admitted_call<'b, T>(
    package: &CheckedPackage,
    models: &super::AdmittedModels,
    call: &Call,
    selected: &Selected<'_>,
    objects: &ObjectEnvironment,
    ctx: &mut fsl_eval::context::EvalContext<'b>,
    complete: impl FnOnce(
        &Forms<'_>,
        Vec<Value>,
        &ObjectEnvironment,
        &std::sync::Mutex<filament_semantic_value::supplied_stop::SuppliedRun>,
        &CallContext<'_, 'b>,
    ) -> Result<T, Box<RunRefusal>>,
) -> Result<T, Box<RunRefusal>> {
    let bounds = ctx.bounds();
    let storage = ctx.builder().clone();
    let route = route_view(ctx);
    let own_package = package.checked().package_name();
    let packages = models.packages();
    let model_limits = models.limits;
    let bound_world;
    let objects = if call.snapshot.is_some() {
        bound_world = bind_snapshot_populations(
            objects,
            models.models().iter().map(|model| &model.view),
            selected.parameters,
            call,
            &route,
        )?;
        &bound_world
    } else {
        objects
    };
    // A stop while resolving a declared type's universe is kept here and
    // returned in place of whatever the argument read made of the miss.
    let universe_stop = std::cell::Cell::new(None);
    let universe_of = |declared: &filament_exact::EffectiveId| {
        match fsl_semantics::model::observation::population_universe_for(
            package.checker_record().model_inputs(),
            packages,
            model_limits,
            declared.clone(),
            bounds,
            &storage,
        ) {
            Ok(universe) => Some(universe),
            Err(fsl_semantics::model::observation::AdmissionFailure::Stopped(stop)) => {
                universe_stop.set(Some(stop_refusal(&route, stop)));
                None
            }
            Err(fsl_semantics::model::observation::AdmissionFailure::Recorded(record)) => {
                universe_stop.set(Some(Box::new(RunRefusal::Stopped(Box::new(record)))));
                None
            }
            Err(_) => None,
        }
    };
    let catalog_result = if call.canonical_values && call.snapshot.is_some() {
        Some(
            fsl_package_read::reference_catalog::ReferenceCatalog::from_checked_call(
                package,
                models.selected_models(),
                bounds,
                &storage,
            ),
        )
    } else {
        None
    };
    bounds.poll().map_err(|stop| stop_refusal(&route, stop))?;
    let reference_catalog = catalog_result
        .transpose()
        .map_err(super::run_value::catalog_refusal)?;
    let references = reference_catalog
        .as_ref()
        .map(|catalog| {
            crate::reference_codec::ReferenceCodec::for_checked_call(
                catalog,
                package,
                models.selected_models(),
                objects,
            )
        })
        .transpose()
        .map_err(super::run_value::reference_refusal)?;
    let supplied_run = std::sync::Mutex::new(
        filament_semantic_value::supplied_stop::SuppliedRun::new(
            call.supplied,
            bounds.clone(),
            storage.clone(),
        )
        .map_err(|stop| Box::new(RunRefusal::Supplied(stop)))?,
    );
    let restore_reference = |value: &serde_json::Value| {
        references
            .as_ref()
            .ok_or(ReadStop::Fault("call-has-reference-catalog"))?
            .restore_reference(
                value,
                crate::reference_budget::ReferenceResources::new(bounds, &storage),
                usize::MAX,
            )
            .map_err(|error| ReadStop::Refusal(super::run_value::reference_refusal(error)))
    };
    let ctx: CallContext<'_, 'b> = std::cell::RefCell::new(ctx);
    let encode_value = |value: &Value| {
        super::run_value::write_run_value(
            value,
            (
                package.checked().scope().types(),
                package.checked().scope().enums(),
                package.checked().scope().variant_types(),
                None,
            ),
            references.as_ref(),
            &ctx.borrow(),
        )
    };
    let world = call.snapshot.as_ref().map(|_| super::run_value::World {
        objects,
        universe_of: &universe_of,
        restore_reference: references.as_ref().map(|_| {
            &restore_reference
                as &dyn Fn(&serde_json::Value) -> Result<filament_exact::ObjectReference, ReadStop>
        }),
    });
    let forms = Forms::new(
        package.checked().scope().types(),
        package.checked().scope().enums(),
        &route,
    )
    .with_canonical_writer(&encode_value)
    .in_world(own_package, world.as_ref());
    let read = admit_wire_arguments(&forms, selected.parameters, call, &supplied_run, &route);
    if let Some(refusal) = universe_stop.take() {
        return Err(refusal);
    }
    let mut read = read?;
    let arguments = bind_arguments(selected.parameters, std::mem::take(&mut read.arguments))?;
    admit_model_arguments(
        models.models(),
        package.checked().scope().types(),
        selected.parameters,
        &arguments,
        objects,
        &route,
    )?;
    let composite = CompositeBounds::of(
        models.models().iter().map(|model| &model.view),
        bounds,
        &storage,
    )
    .map_err(|stop| stop_refusal(&route, stop))?;
    admit_unit_bounds(
        &composite,
        package.checked().scope().types(),
        selected.parameters,
        &arguments,
        Some(SuppliedForms {
            forms: &forms,
            wire: &call.wire_arguments,
            canonical: &read.canonical,
        }),
        &route,
    )?;

    // Completion can write a canonical result through `encode_value`, which
    // reads this same context. Let the callback borrow it only around the
    // execution call, before that writer runs.
    complete(&forms, arguments, objects, &supplied_run, &ctx)
}

fn relationship_package_selection(
    emitted: &super::EmittedUnit,
) -> Result<filament_observation::PackageSelection, Box<RunRefusal>> {
    let package = emitted.package();
    let value: serde_json::Value = serde_json::from_slice(package.bytes()).map_err(|_| {
        Box::new(RunRefusal::Fault(InternalFault::new(
            "relationship-admission",
            "emitted-package-bytes-are-json",
        )))
    })?;
    let digest = filament_canonical::sha256(&value, filament_canonical::Limits::new(u64::MAX))
        .map_err(|_| {
            Box::new(RunRefusal::Fault(InternalFault::new(
                "relationship-admission",
                "emitted-package-canonical-digest-is-available",
            )))
        })?;
    Ok(super::relationships::package_selection(
        package.name().to_owned(),
        *digest.as_bytes(),
    ))
}

/// Converts the relationship resolver's typed outcome into the native-run call outcome.
pub fn relationship_call_outcome(
    outcome: filament_observation::AdmissionOutcome,
    producer: &filament_observation::AdmittedStaticBundle,
) -> Option<CallOutcome> {
    use filament_observation::{AdmissionOutcome, RefusalCause, ResourceKind};

    match outcome {
        AdmissionOutcome::Available { .. } => None,
        AdmissionOutcome::Incomplete { reasons } => Some(CallOutcome::RelationshipIncomplete(
            reasons
                .iter()
                .map(|reason| relationship_incomplete_reason(reason, producer))
                .collect(),
        )),
        AdmissionOutcome::Refused {
            cause: RefusalCause::ResourceLimit { limit },
        } => Some(CallOutcome::RelationshipLimit(match limit {
            ResourceKind::Records => "max_records",
            ResourceKind::Members => "max_members",
            ResourceKind::Relationships => "max_relationships",
            ResourceKind::RequiredRelationships => "max_required_relationships",
        })),
        AdmissionOutcome::Refused { cause } => {
            let (cause_name, fields) = relationship_refusal(&cause, producer);
            Some(CallOutcome::Refused(CallRefusal::Record {
                code: CatalogCode::new("invalid_runtime_input", cause_name),
                fields,
                locus: None,
                location: None,
            }))
        }
    }
}

fn relationship_incomplete_reason(
    reason: &filament_observation::IncompleteReason,
    producer: &filament_observation::AdmittedStaticBundle,
) -> serde_json::Value {
    use filament_observation::IncompleteReason;

    let (code, fields) = match reason {
        IncompleteReason::MissingValuation { record } => (
            "missing-valuation",
            serde_json::json!({"record": record.as_str()}),
        ),
        IncompleteReason::MissingMembership => ("missing-membership", serde_json::json!({})),
        IncompleteReason::MissingRelationship { required } => (
            "missing-relationship",
            serde_json::json!({"required": required_relationship_json(required, producer)}),
        ),
        IncompleteReason::IncompleteRelationshipExtent { required } => (
            "incomplete-relationship-extent",
            serde_json::json!({"required": required_relationship_json(required, producer)}),
        ),
        IncompleteReason::MissingClosure => ("missing-closure", serde_json::json!({})),
    };
    serde_json::json!({"code": code, "fields": fields})
}

fn required_relationship_json(
    required: &filament_observation::RequiredRelationship,
    producer: &filament_observation::AdmittedStaticBundle,
) -> String {
    #[derive(serde::Serialize)]
    struct Revision {
        namespace: String,
        value: String,
    }
    #[derive(serde::Serialize)]
    struct Digest {
        label: String,
        value: String,
    }
    #[derive(serde::Serialize)]
    struct Authority {
        bundle_identity: String,
        bundle_revision: Revision,
        digest: Digest,
    }
    #[derive(serde::Serialize)]
    struct Subject {
        authority: Authority,
        subject_kind: String,
        authority_local_object_identity: String,
    }
    #[derive(serde::Serialize)]
    struct Slot {
        declaration_identity: String,
        authority: Authority,
        interface_version: String,
        source: Subject,
        target: Subject,
    }

    let subject = |subject: &filament_observation::QualifiedSubject| {
        let key = subject.authority();
        Subject {
            authority: Authority {
                bundle_identity: key.bundle_identity.clone(),
                bundle_revision: Revision {
                    namespace: key.bundle_revision.namespace.clone(),
                    value: key.bundle_revision.value.clone(),
                },
                digest: Digest {
                    label: key.digest.label.clone(),
                    value: key.digest.value.clone(),
                },
            },
            subject_kind: std::str::from_utf8(subject.kind().as_bytes())
                .expect("request subject kinds were decoded from UTF-8 text")
                .to_owned(),
            authority_local_object_identity: lower_hex(subject.identity().as_bytes()),
        }
    };
    let value = Slot {
        declaration_identity: required.declaration_identity().to_owned(),
        authority: {
            let key = producer.key();
            Authority {
                bundle_identity: key.bundle_identity.clone(),
                bundle_revision: Revision {
                    namespace: key.bundle_revision.namespace.clone(),
                    value: key.bundle_revision.value.clone(),
                },
                digest: Digest {
                    label: key.digest.label.clone(),
                    value: key.digest.value.clone(),
                },
            }
        },
        interface_version: producer.interface_version().to_owned(),
        source: subject(required.source()),
        target: subject(required.target()),
    };
    serde_json::to_string(&value).expect("string-only required-slot JSON serialization succeeds")
}

fn lower_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut result = String::with_capacity(bytes.len().saturating_mul(2));
    for byte in bytes {
        result.push(char::from(HEX[usize::from(byte >> 4)]));
        result.push(char::from(HEX[usize::from(byte & 0x0f)]));
    }
    result
}

fn relationship_refusal(
    refusal: &filament_observation::RefusalCause,
    producer: &filament_observation::AdmittedStaticBundle,
) -> (&'static str, BTreeMap<&'static str, String>) {
    use filament_observation::{ReferenceRefusal, RefusalCause};
    let no_fields = BTreeMap::new();
    match refusal {
        RefusalCause::InvalidSelection(field) => (
            "invalid-selection",
            BTreeMap::from([("selection", selection_field(*field).to_owned())]),
        ),
        RefusalCause::ProducerVersion => ("producer-version", no_fields),
        RefusalCause::BindingMismatch { record, field } => (
            "binding-mismatch",
            BTreeMap::from([
                ("record", record.as_str().to_owned()),
                ("field", binding_field(*field).to_owned()),
            ]),
        ),
        RefusalCause::SubjectMismatch { record } => (
            "subject-mismatch",
            BTreeMap::from([("record", record.as_str().to_owned())]),
        ),
        RefusalCause::InvalidReference(reference) => match reference {
            ReferenceRefusal::Empty(component) => (
                "invalid-reference-empty",
                BTreeMap::from([("component", reference_component(*component).to_owned())]),
            ),
            ReferenceRefusal::ForeignAuthority => {
                ("invalid-reference-foreign-authority", no_fields)
            }
            ReferenceRefusal::WrongSubjectKind => {
                ("invalid-reference-wrong-subject-kind", no_fields)
            }
            ReferenceRefusal::UnknownRelationshipDeclaration { identity } => (
                "invalid-reference-unknown-relationship-declaration",
                BTreeMap::from([("identity", identity.clone())]),
            ),
            ReferenceRefusal::ReversedEndpoints => {
                ("invalid-reference-reversed-endpoints", no_fields)
            }
            ReferenceRefusal::WrongEndpointKind { endpoint } => (
                "invalid-reference-wrong-endpoint-kind",
                BTreeMap::from([(
                    "endpoint",
                    match endpoint {
                        filament_observation::EndpointSide::Source => "source",
                        filament_observation::EndpointSide::Target => "target",
                    }
                    .to_owned(),
                )]),
            ),
        },
        RefusalCause::RelationshipIdentityContradiction { identity } => (
            "relationship-identity-contradiction",
            BTreeMap::from([("identity", lower_hex(identity.as_bytes()))]),
        ),
        RefusalCause::RelationshipConflict { required } => (
            "relationship-conflict",
            BTreeMap::from([("required", required_relationship_json(required, producer))]),
        ),
        RefusalCause::AmbiguousRelationship { required } => (
            "ambiguous-relationship",
            BTreeMap::from([("required", required_relationship_json(required, producer))]),
        ),
        RefusalCause::ClockMismatch { record } => (
            "clock-mismatch",
            BTreeMap::from([("record", record.as_str().to_owned())]),
        ),
        RefusalCause::InvalidWindow => ("invalid-window", no_fields),
        RefusalCause::DuplicateRecord { record } => (
            "duplicate-record",
            BTreeMap::from([("record", record.as_str().to_owned())]),
        ),
        RefusalCause::DuplicateMember { record } => (
            "duplicate-member",
            BTreeMap::from([("record", record.as_str().to_owned())]),
        ),
        RefusalCause::MemberRecordMismatch { member, record } => (
            "member-record-mismatch",
            BTreeMap::from([
                ("member", member.as_str().to_owned()),
                ("record", record.as_str().to_owned()),
            ]),
        ),
        RefusalCause::DerivedIdentityMismatch { artifact } => (
            "derived-identity-mismatch",
            BTreeMap::from([("artifact", owner_artifact(*artifact).to_owned())]),
        ),
        RefusalCause::ResourceLimit { .. } => ("resource-limit", no_fields),
    }
}

fn selection_field(value: filament_observation::SelectionField) -> &'static str {
    use filament_observation::SelectionField::*;
    match value {
        PackageFormat => "package-format",
        PackageIdentity => "package-identity",
        BindingIdentity => "binding-identity",
        BindingSourceIdentity => "binding-source-identity",
        BindingSchemaIdentity => "binding-schema-identity",
        BindingSignalIdentity => "binding-signal-identity",
        BindingTriggerIdentity => "binding-trigger-identity",
        BindingUnit => "binding-unit",
        PopulationIdentity => "population-identity",
        Closure => "closure",
        Scope => "scope",
        RecordIdentity => "record-identity",
        MemberIdentity => "member-identity",
        RelationshipExtent => "relationship-extent",
    }
}

fn binding_field(value: filament_observation::BindingField) -> &'static str {
    use filament_observation::BindingField::*;
    match value {
        Binding => "binding",
        Source => "source",
        Schema => "schema",
        Signal => "signal",
        Trigger => "trigger",
        Unit => "unit",
    }
}

fn reference_component(value: filament_observation::ReferenceComponent) -> &'static str {
    use filament_observation::ReferenceComponent::*;
    match value {
        SubjectKind => "subject-kind",
        SubjectIdentity => "subject-identity",
        RelationshipIdentity => "relationship-identity",
        RelationshipDeclaration => "relationship-declaration",
    }
}

fn owner_artifact(value: filament_observation::OwnerArtifact) -> &'static str {
    use filament_observation::OwnerArtifact::*;
    match value {
        Membership => "membership",
        MembershipDocument => "membership-document",
        Population => "population",
        MembershipPopulation => "membership-population",
        ObservationSources => "observation-sources",
        Observation => "observation",
        CausalRelationship => "causal-relationship",
    }
}

/// FR-650 "Population argument": FR-084 admission binds each population the
/// call names for a `Population<T>[N]` parameter, with the parameter's
/// declared maximum, and FR-089 records its identity in the object context.
#[implements("FSpec-FR-650-AC-4")]
pub(super) fn bind_snapshot_populations<'a>(
    objects: &ObjectEnvironment,
    views: impl IntoIterator<Item = &'a fsl_semantics::model::normalize::EffectiveView> + Clone,
    parameters: &[(String, ValueType)],
    call: &Call,
    exec: &Exec,
) -> Result<ObjectEnvironment, Box<RunRefusal>> {
    let Some(snapshot) = call.snapshot.as_ref() else {
        return Ok(objects.clone());
    };
    let mut environment = objects.clone();
    for (position, (name, value_type)) in parameters.iter().enumerate() {
        let ValueType::Population(maximum) = value_type else {
            continue;
        };
        let Some(named) = call
            .wire_arguments
            .iter()
            .find(|argument| argument.parameter == *name)
            .and_then(|argument| argument.value.get("population"))
            .and_then(serde_json::Value::as_str)
        else {
            continue;
        };
        environment = bind_snapshot_population_views(
            environment,
            views.clone(),
            named,
            *maximum,
            position,
            snapshot.admission_limits,
            exec,
        )?;
    }
    Ok(environment)
}

/// Binds one named population from an already admitted snapshot, preserving
/// the declared maximum of its parameter.
#[implements("FSpec-FR-650-AC-4")]
#[doc(hidden)]
pub fn bind_snapshot_population(
    objects: ObjectEnvironment,
    models: &[fsl_semantics::model::intake::SelectedModel],
    named: &str,
    maximum: Option<u64>,
    position: usize,
    exec: &Exec,
) -> Result<ObjectEnvironment, Box<RunRefusal>> {
    bind_snapshot_population_views(
        objects,
        models.iter().map(|model| &model.view),
        named,
        maximum,
        position,
        fsl_semantics::model::population::PopulationAdmissionLimits::default(),
        exec,
    )
}

#[implements("FSpec-FR-650-AC-4")]
fn bind_snapshot_population_views<'a>(
    objects: ObjectEnvironment,
    views: impl IntoIterator<Item = &'a fsl_semantics::model::normalize::EffectiveView>,
    named: &str,
    maximum: Option<u64>,
    position: usize,
    admission_limits: fsl_semantics::model::population::PopulationAdmissionLimits,
    exec: &Exec,
) -> Result<ObjectEnvironment, Box<RunRefusal>> {
    use fsl_semantics::model::dispatch::GeneralizationClosure;
    use fsl_semantics::model::domain_package::DomainPackageRecord;
    use fsl_semantics::model::population::{
        admit_binding, AdmissionOutcome, AdmissionSteps, PopulationDocument, PopulationMember,
    };

    let Some(members) = objects.population_members(
        &fsl_semantics::model::key::PopulationKey::decode(named.to_owned()),
    ) else {
        return Ok(objects);
    };
    let wrong = || Box::new(RunRefusal::WrongValueKind { position });
    let Some((view, key)) = views.into_iter().find_map(|view| {
        view.domain_package()
            .records
            .iter()
            .find_map(|record| match record {
                DomainPackageRecord::Population(population) if population.key.node == named => {
                    Some((view, population.key.clone()))
                }
                _ => None,
            })
    }) else {
        return Ok(objects);
    };
    let documents = members
        .iter()
        .map(|member| {
            view.type_identities()
                .iter()
                .find(|(_, identity)| *identity == member.object_type())
                .map(|(declaration, _)| PopulationMember {
                    object: member.object().as_str().to_owned(),
                    type_identity: declaration.clone(),
                    field_values: Vec::new(),
                })
        })
        .collect::<Option<Vec<_>>>()
        .ok_or_else(wrong)?;
    let document = PopulationDocument {
        model_identity: view.model_selection().identity.clone(),
        members: documents,
    };
    let mut admission = AdmissionSteps::new(admission_limits);
    let binding = match admit_binding(
        view,
        &document,
        &key,
        GeneralizationClosure::Closed,
        maximum,
        &mut admission,
        exec.bounds(),
        exec.storage().budget(),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        AdmissionOutcome::Incomplete(incomplete) => {
            return Err(Box::new(RunRefusal::PopulationIncomplete {
                position,
                incomplete,
            }));
        }
        AdmissionOutcome::Fault(fault) => return Err(Box::new(RunRefusal::Fault(fault))),
        AdmissionOutcome::Stopped(stop) => return Err(stop_refusal(exec, stop)),
        AdmissionOutcome::Refused(_) | AdmissionOutcome::UnknownClosure(_) => {
            return Err(wrong());
        }
    };
    objects.with_population(binding).map_err(|_| wrong())
}

/// FR-650 "Arguments": the object world of the call's snapshot, admitted
/// as FR-109's `Function` selection admits its snapshot.
fn admit_call_snapshot(
    package: &CheckedPackage,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    snapshot: &CallSnapshot,
    exec: &Exec,
) -> Result<ObjectEnvironment, Box<RunRefusal>> {
    use fsl_semantics::model::observation::AdmissionFailure;
    let provision = BTreeMap::from([(
        snapshot.observation.reference.clone(),
        snapshot.observation.bytes.clone(),
    )]);
    match fsl_semantics::model::observation::admit_current_snapshot(
        package.checker_record().model_inputs(),
        package.checked().scope().types(),
        packages,
        model_limits,
        &provision,
        &snapshot.observation.reference,
        snapshot.limits,
        exec.bounds(),
        exec.storage().budget(),
    ) {
        Ok((environment, _)) => Ok(environment),
        Err(AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record)) => {
            Err(Box::new(RunRefusal::ObjectEnvironment(record)))
        }
        Err(AdmissionFailure::Fault(fault)) => Err(Box::new(RunRefusal::Fault(fault))),
        Err(AdmissionFailure::Stopped(stop)) => Err(stop_refusal(exec, stop)),
        Err(AdmissionFailure::Recorded(record)) => {
            Err(Box::new(RunRefusal::Stopped(Box::new(record))))
        }
    }
}

/// The selected function: its S6a name and declared parameters.
#[doc(hidden)]
pub struct Selected<'a> {
    #[doc(hidden)]
    pub name: fsl_foundation::QualifiedName,
    #[doc(hidden)]
    pub parameters: &'a [(String, ValueType)],
}

/// Resolve `function` by one-segment name lookup in `package`'s
/// declarations (OQ-5, as `fsl_replay::replay` does), refusing shapes FR-100
/// names before ever looking one up.
#[doc(hidden)]
pub fn select<'a>(
    package: &'a CheckedPackage,
    function: &str,
    exec: &Exec,
) -> Result<Selected<'a>, Box<RunRefusal>> {
    let missing = || {
        Box::new(RunRefusal::MissingDeclaration {
            function: function.to_owned(),
        })
    };
    let mut segments = function.split('.');
    let Some(first) = segments.next() else {
        return Err(missing());
    };
    if segments.next().is_some() {
        return Err(missing());
    }
    if first.is_empty() || !is_identifier(first) {
        return Err(missing());
    }
    let callable = package
        .checked()
        .functions()
        .callable(first)
        .ok_or_else(missing)?;
    let graph_scope = package.checked().scope();
    let result_has_form =
        Forms::new(graph_scope.types(), graph_scope.enums(), exec).has_form(callable.result())?;
    if !result_has_form {
        return Err(Box::new(RunRefusal::UnsupportedResult {
            function: function.to_owned(),
            reason: UnsupportedResultReason::NoRunValueForm,
        }));
    }
    let name =
        fsl_foundation::QualifiedName::unqualified(first, exec.bounds(), exec.storage().budget())
            .map_err(|error| match error {
            fsl_foundation::QualifiedNameError::Stopped(stop) => stop_refusal(exec, stop),
            fsl_foundation::QualifiedNameError::Invalid(_) => missing(),
        })?;
    Ok(Selected {
        name,
        parameters: callable.parameters(),
    })
}

/// An ASCII identifier: a letter or `_`, then letters, digits or `_`.
pub(crate) fn is_identifier(segment: &str) -> bool {
    let mut bytes = segment.bytes();
    match bytes.next() {
        Some(byte) if byte.is_ascii_alphabetic() || byte == b'_' => {}
        _ => return false,
    }
    bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

/// Read each request-written argument (FR-650) as the value of its
/// parameter's declared type, after the binding-name checks of FR-100 and in
/// declared parameter order, stopping at the first defect. Returns every
/// argument as a typed one.
#[implements("FR-650-AC-25")]
pub(crate) fn admit_wire_arguments(
    forms: &Forms<'_>,
    parameters: &[(String, ValueType)],
    call: &Call,
    run: &std::sync::Mutex<filament_semantic_value::supplied_stop::SuppliedRun>,
    exec: &Exec,
) -> Result<ReadArguments, Box<RunRefusal>> {
    if call.wire_arguments.is_empty() {
        return Ok(ReadArguments {
            arguments: copy_arguments(&call.arguments, exec)?,
            canonical: BTreeMap::new(),
        });
    }
    let mut bound = vec![false; parameters.len()];
    let names = call
        .arguments
        .iter()
        .map(|argument| &argument.parameter)
        .chain(
            call.wire_arguments
                .iter()
                .map(|argument| &argument.parameter),
        );
    for name in names {
        let position = parameters
            .iter()
            .position(|(parameter, _)| parameter == name)
            .ok_or_else(|| {
                Box::new(RunRefusal::UnknownParameter {
                    parameter: name.clone(),
                })
            })?;
        if std::mem::replace(&mut bound[position], true) {
            return Err(Box::new(RunRefusal::DuplicateArgument {
                parameter: name.clone(),
            }));
        }
    }
    if let Some((_, (name, _))) = bound.iter().zip(parameters).find(|(bound, _)| !**bound) {
        return Err(Box::new(RunRefusal::UnboundParameter {
            parameter: name.clone(),
        }));
    }
    let mut read_arguments = ReadArguments {
        arguments: copy_arguments(&call.arguments, exec)?,
        canonical: BTreeMap::new(),
    };
    for (position, (name, value_type)) in parameters.iter().enumerate() {
        let Some(wire) = call
            .wire_arguments
            .iter()
            .find(|argument| argument.parameter == *name)
        else {
            continue;
        };
        // A parameter with no run value form refuses whatever the value is.
        if !forms.has_form(value_type)? {
            return Err(Box::new(RunRefusal::UnsupportedParameter { position }));
        }
        let read = if let Some(selected) = &wire.selected_object {
            forms.read(&serde_json::json!({"reference": {"population": selected.population, "key": selected.key}}), value_type)
        } else if call.canonical_values {
            forms
                .read_canonical_with_form(&wire.value, value_type)
                .map(|(value, form)| {
                    read_arguments.canonical.insert(name.clone(), form);
                    value
                })
        } else {
            match &*wire.value {
                serde_json::Value::Number(number) => match number.as_i64() {
                    Some(number) => forms.bare_integer(number, value_type),
                    None => Err(ReadStop::Defect(ArgumentDefect {
                        code: Code::InvalidRuntimeInput,
                        cause: "wrong-value-kind",
                        path: String::new(),
                        unit_bound: None,
                    })),
                },
                form => forms.read(form, value_type),
            }
        };
        let value = read.map_err(|stop| {
            Box::new(match stop {
                ReadStop::Defect(defect) => RunRefusal::Argument { position, defect },
                ReadStop::Fault(invariant) => {
                    RunRefusal::Fault(InternalFault::new("call", invariant))
                }
                ReadStop::Refusal(refusal) => return refusal,
            })
        })?;
        if call.canonical_values {
            forms
                .admit_supplied(
                    &mut run.lock().expect("supplied admission does not unwind"),
                    position,
                    value_type,
                    &value,
                )
                .map_err(|failure| convert_call_failure(failure.into(), exec))?;
        }
        read_arguments.arguments.push(CallArgument {
            parameter: name.clone(),
            value,
        });
    }
    Ok(read_arguments)
}

/// Copy the request's typed arguments under the route's bounds and builder
/// storage; a stop is the run's stop, never a refusal.
pub(crate) fn copy_arguments(
    arguments: &[CallArgument],
    exec: &Exec,
) -> Result<Vec<CallArgument>, Box<RunRefusal>> {
    arguments
        .iter()
        .map(|argument| {
            Ok(CallArgument {
                parameter: argument.parameter.clone(),
                value: argument
                    .value
                    .checked_copy(exec.bounds(), exec.storage().budget())
                    .map_err(|stop| stop_refusal(exec, stop))?,
            })
        })
        .collect()
}

/// Join each argument to the parameter of the same declared name (refusing
/// an unknown or twice-bound parameter, and an unbound one, before any value
/// is converted -- FND-010: binding order is checked in full before any
/// value's kind is), then convert each bound value to its parameter's
/// declared type, ordered by declared parameter position.
pub(crate) fn bind_arguments(
    parameters: &[(String, ValueType)],
    arguments: Vec<CallArgument>,
) -> Result<Vec<Value>, Box<RunRefusal>> {
    let mut slots: Vec<Option<Value>> = std::iter::repeat_with(|| None)
        .take(parameters.len())
        .collect();
    for argument in arguments {
        let position = parameters
            .iter()
            .position(|(name, _)| *name == argument.parameter)
            .ok_or_else(|| {
                Box::new(RunRefusal::UnknownParameter {
                    parameter: argument.parameter.clone(),
                })
            })?;
        let slot = slots.get_mut(position).ok_or_else(|| {
            Box::new(RunRefusal::UnknownParameter {
                parameter: argument.parameter.clone(),
            })
        })?;
        if slot.replace(argument.value).is_some() {
            return Err(Box::new(RunRefusal::DuplicateArgument {
                parameter: argument.parameter,
            }));
        }
    }
    // Every parameter is bound before any is converted: an unbound
    // parameter at a later position refuses before a wrong-kind value at an
    // earlier one is ever inspected (FND-010).
    let bound: Vec<Value> = slots
        .into_iter()
        .zip(parameters)
        .map(|(value, (name, _))| {
            value.ok_or_else(|| {
                Box::new(RunRefusal::UnboundParameter {
                    parameter: name.clone(),
                })
            })
        })
        .collect::<Result<_, _>>()?;
    bound
        .into_iter()
        .zip(parameters)
        .enumerate()
        .map(|(position, (value, (_, value_type)))| argument_value(position, value, value_type))
        .collect()
}

/// Convert an input value to the parameter's declared type. Integer inputs
/// retain FR-098's `0`/`1` Boolean shorthand; typed model values already
/// carry their admission identity and are passed to S6a for model-aware
/// validation.
pub(crate) fn argument_value(
    position: usize,
    value: Value,
    value_type: &ValueType,
) -> Result<Value, Box<RunRefusal>> {
    let wrong = || Box::new(RunRefusal::WrongValueKind { position });
    match value_type {
        ValueType::Boolean => match value {
            Value::Boolean(value) => Ok(Value::Boolean(value)),
            Value::Integer(value) if value == Integer::from(0_i64) => Ok(Value::Boolean(false)),
            Value::Integer(value) if value == Integer::from(1_i64) => Ok(Value::Boolean(true)),
            _ => Err(wrong()),
        },
        ValueType::Integer | ValueType::Int(_) => match value {
            Value::Integer(value) => Ok(Value::Integer(value)),
            _ => Err(wrong()),
        },
        ValueType::String => match value {
            Value::String(value) => Ok(Value::String(value)),
            _ => Err(wrong()),
        },
        ValueType::Bytes => match value {
            Value::Bytes(value) => Ok(Value::Bytes(value)),
            _ => Err(wrong()),
        },
        ValueType::JsonObject => match value {
            Value::JsonObject(value) => Ok(Value::JsonObject(value)),
            _ => Err(wrong()),
        },
        ValueType::Uuid => match value {
            Value::Uuid(value) => Ok(Value::Uuid(value)),
            _ => Err(wrong()),
        },
        ValueType::Timestamp => match value {
            Value::Timestamp(value) => Ok(Value::Timestamp(value)),
            _ => Err(wrong()),
        },
        ValueType::Reference(_) => match value {
            Value::Reference(value) => Ok(Value::Reference(value)),
            _ => Err(wrong()),
        },
        ValueType::ClockReference => Err(wrong()),
        ValueType::Population(_) => match value {
            Value::Population(value) => Ok(Value::Population(value)),
            _ => Err(wrong()),
        },
        // A value of these types arrives admitted against its declared type
        // (FR-650) or is checked by S6a admission; only its kind is read here.
        ValueType::Rational(_) => match value {
            Value::Rational(value) => Ok(Value::Rational(value)),
            _ => Err(wrong()),
        },
        ValueType::Decimal(_) => match value {
            Value::Decimal(value) => Ok(Value::Decimal(value)),
            _ => Err(wrong()),
        },
        ValueType::Float(_) => match value {
            Value::Float(value) => Ok(Value::Float(value)),
            _ => Err(wrong()),
        },
        ValueType::Text(_) => match value {
            Value::Text(value) => Ok(Value::Text(value)),
            _ => Err(wrong()),
        },
        ValueType::Enum(_) => match value {
            Value::Enum(value) => Ok(Value::Enum(value)),
            _ => Err(wrong()),
        },
        ValueType::Option(_) => match value {
            Value::Option(value) => Ok(Value::Option(value)),
            _ => Err(wrong()),
        },
        ValueType::Composite(_) => match value {
            Value::Composite(value) => Ok(Value::Composite(value)),
            Value::Union(value) => Ok(Value::Union(value)),
            _ => Err(wrong()),
        },
        ValueType::Collection(_) => match value {
            Value::Collection(value) => Ok(Value::Collection(value)),
            _ => Err(wrong()),
        },
        ValueType::Quantity(_) | ValueType::BoundedQuantity(_) | ValueType::CarriedQuantity(_) => {
            match value {
                Value::Quantity(value) => Ok(Value::Quantity(value)),
                _ => Err(wrong()),
            }
        }
        ValueType::Map(_) => match value {
            Value::Map(value) => Ok(Value::Map(value)),
            _ => Err(wrong()),
        },
    }
}

/// A call's arguments as read, with the run form each canonical wire argument
/// was read as, by parameter name.
pub(crate) struct ReadArguments {
    pub(crate) arguments: Vec<CallArgument>,
    pub(crate) canonical: BTreeMap<String, serde_json::Value>,
}

impl Drop for ReadArguments {
    #[implements("FR-356-AC-14")]
    fn drop(&mut self) {
        drop(std::mem::take(&mut self.arguments));
        for form in std::mem::take(&mut self.canonical).into_values() {
            fsl_foundation::node_wire::discard_node_json(form);
        }
    }
}

/// What a call supplied as wire arguments, and how it was read.
pub(crate) struct SuppliedForms<'a, 'f> {
    pub(crate) forms: &'a Forms<'f>,
    pub(crate) wire: &'a [WireArgument],
    pub(crate) canonical: &'a BTreeMap<String, serde_json::Value>,
}

/// Refuse an argument holding a quantity beyond a unit bound on the slot of
/// a model composite (FSpec FR-154 "Unit bounds"), naming the argument's
/// position and the path inside its value as the caller wrote it.
#[implements("FR-650-AC-24")]
pub(crate) fn admit_unit_bounds(
    bounds: &CompositeBounds,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    parameters: &[(String, ValueType)],
    arguments: &[Value],
    supplied: Option<SuppliedForms<'_, '_>>,
    exec: &Exec,
) -> Result<(), Box<RunRefusal>> {
    for (position, ((parameter, _), argument)) in parameters.iter().zip(arguments).enumerate() {
        let wire = supplied.as_ref().and_then(|supplied| {
            let written = &supplied
                .wire
                .iter()
                .find(|wire| wire.parameter == *parameter)?
                .value;
            let written: &serde_json::Value = written;
            Some(match supplied.canonical.get(parameter) {
                Some(read) => (supplied.forms, read, Some(written)),
                None => (supplied.forms, written, None),
            })
        });
        let defect = unit_bound_defect(
            bounds,
            types,
            argument,
            wire,
            (exec.bounds(), exec.storage().budget()),
        )
        .map_err(|stop| match stop {
            super::run_value::UnitBoundStop::Stopped(stop) => stop_refusal(exec, stop),
            super::run_value::UnitBoundStop::Refused(refusal) => refusal,
        })?;
        if let Some(defect) = defect {
            return Err(Box::new(RunRefusal::Argument { position, defect }));
        }
    }
    Ok(())
}

/// Check the parts of model-reference admission that the public call facade
/// can verify from the selected model views and the supplied object closure.
/// S6a repeats the shared type and closure checks at its evaluator boundary;
/// keeping this guard here also covers unused arguments and preserves the
/// typed facade refusal arms before evaluation starts.
pub(crate) fn admit_model_arguments(
    models: &[fsl_semantics::model::intake::SelectedModel],
    types: &filament_semantic_value::declaration::TypeEnvironment,
    parameters: &[(String, ValueType)],
    arguments: &[Value],
    objects: &ObjectEnvironment,
    exec: &Exec,
) -> Result<(), Box<RunRefusal>> {
    let (bounds, storage) = (exec.bounds(), exec.storage().budget());
    for (position, ((parameter, value_type), argument)) in
        parameters.iter().zip(arguments).enumerate()
    {
        if let (ValueType::Population(maximum), Value::Population(population_id)) =
            (value_type, argument)
        {
            let Some(binding) = objects.resolve_population(population_id.clone()) else {
                return Err(Box::new(RunRefusal::WrongValueKind { position }));
            };
            if binding.declared_maximum() != *maximum {
                return Err(Box::new(RunRefusal::WrongValueKind { position }));
            }
            let Some(expected) = models.first().map(|model| model.view.model_selection()) else {
                return Err(Box::new(RunRefusal::WrongValueKind { position }));
            };
            if !models
                .iter()
                .any(|model| model.view.model_selection() == binding.model_selection())
            {
                return Err(Box::new(RunRefusal::Admission {
                    position,
                    refusal: ModelRefusal {
                        code: Code::ForeignReference,
                        cause: ModelRefusalCause::ForeignModelSelection {
                            actual: OfferedSelection::Population(binding.population_key().clone()),
                            expected: expected.clone(),
                        },
                        detail: format!(
                            "population {}/{} names model {}, expected {}",
                            binding.population_key().package,
                            binding.population_key().node,
                            binding.model_identity(),
                            expected.identity
                        ),
                    },
                }));
            }
            continue;
        }
        let (ValueType::Reference(declared), Value::Reference(reference)) = (value_type, argument)
        else {
            continue;
        };
        // The first declared type naming `declared` whose universe has an
        // identity; a stop while building one is the run's stop.
        let mut expected_model = None;
        'models: for model in models {
            for (key, identity) in model.view.type_identities() {
                if identity != declared {
                    continue;
                }
                let Some(universe) = model.view.object_universe_of(key) else {
                    continue;
                };
                match universe.identity(bounds, storage) {
                    Ok(expected) => {
                        expected_model = Some((model, expected));
                        break 'models;
                    }
                    Err(fsl_semantics::model::normalize::UniverseIdentityError::Stopped(stop)) => {
                        return Err(stop_refusal(exec, stop));
                    }
                    Err(_) => {}
                }
            }
        }
        let supplied_model = models.iter().find(|model| {
            model
                .view
                .type_identities()
                .values()
                .any(|identity| identity == reference.object_type())
        });
        let Some((expected_model, expected)) = expected_model else {
            let Some(supplied_model) = supplied_model else {
                return Err(Box::new(RunRefusal::WrongValueKind { position }));
            };
            let Some((type_name, _)) = supplied_model
                .view
                .type_identities()
                .iter()
                .find(|(_, identity)| *identity == reference.object_type())
            else {
                return Err(Box::new(RunRefusal::WrongValueKind { position }));
            };
            return Err(Box::new(RunRefusal::Admission {
                position,
                refusal: ModelRefusal {
                    code: Code::ForeignReference,
                    cause: ModelRefusalCause::ForeignType {
                        member: parameter.clone(),
                        type_name: type_name.clone(),
                    },
                    detail: format!(
                        "reference parameter {} names undeclared type {}/{}",
                        parameter, type_name.package, type_name.node
                    ),
                },
            }));
        };
        if let Some(supplied_model) = supplied_model {
            if supplied_model.view.model_selection() != expected_model.view.model_selection() {
                return Err(Box::new(RunRefusal::Admission {
                    position,
                    refusal: ModelRefusal {
                        code: Code::ForeignReference,
                        cause: ModelRefusalCause::ForeignModelSelection {
                            actual: OfferedSelection::Document(
                                supplied_model.view.model_selection().identity.clone(),
                            ),
                            expected: expected_model.view.model_selection().clone(),
                        },
                        detail: format!(
                            "reference names model {}, expected {}",
                            supplied_model.view.model_selection().identity,
                            expected_model.view.model_selection().identity
                        ),
                    },
                }));
            }
        }
        if *reference.universe() != expected {
            let spell = |node: &filament_exact::NodeKey| {
                node.to_identity_text(bounds, storage)
                    .map(|text| text.as_str().to_owned())
                    .map_err(|stop| stop_refusal(exec, stop))
            };
            let supplied = spell(reference.universe().root_type())?;
            let required = spell(expected.root_type())?;
            return Err(Box::new(RunRefusal::Admission {
                position,
                refusal: ModelRefusal {
                    code: Code::ForeignReference,
                    detail: format!("reference names universe {supplied}, expected {required}"),
                    cause: ModelRefusalCause::ForeignUniverse {
                        actual: reference.universe().root_type().clone(),
                        expected: expected.clone(),
                        required,
                        supplied,
                    },
                },
            }));
        }
        let admitted = types
            .admits(value_type, argument, bounds, storage)
            .map_err(|error| match error {
                EnvironmentError::Failure(failure) => {
                    Box::new(RunRefusal::Storage { position, failure })
                }
                EnvironmentError::Stopped(stop) => stop_refusal(exec, stop),
            })?;
        if !admitted {
            return Err(Box::new(RunRefusal::WrongValueKind { position }));
        }
        if objects.references_are_unresolved() || !objects.objects().contains(reference) {
            return Err(Box::new(RunRefusal::DanglingReference { position }));
        }
    }
    Ok(())
}

/// `CheckedPackage::call`'s admission failure, converted with no `fsl_eval`
/// path in the conversion's own signature (only in this function body).
#[doc(hidden)]
pub fn convert_call_failure(failure: filament_eval::CallFailure, exec: &Exec) -> Box<RunRefusal> {
    use filament_eval::CallFailure;
    use filament_semantic_value::call::InputRefusal;
    match failure {
        CallFailure::Input(InputRefusal::WrongValueKind { parameter }) => {
            Box::new(RunRefusal::WrongValueKind {
                position: parameter,
            })
        }
        CallFailure::Input(InputRefusal::DanglingReference { parameter }) => {
            Box::new(RunRefusal::DanglingReference {
                position: parameter,
            })
        }
        // `select`/`bind_arguments` already admit the name and arity this
        // module supplies, so no other `InputRefusal` is reachable; treated
        // as an internal fault rather than papered over with a fabricated
        // catalog code.
        CallFailure::Input(_) => Box::new(RunRefusal::Fault(InternalFault::new(
            "call",
            "spine-run-supplies-admitted-name-and-arity",
        ))),
        // FR-049-AC-2: the entry refused the object environment, caller
        // input. The spine's function call path supplies a checked
        // name/argument vector and selects no protocol slot or binder map,
        // so every other admission failure is a broken invariant.
        CallFailure::Admission(failure) => {
            match fsl_eval::value::object_environment_refusal(&failure) {
                Some(record) => Box::new(RunRefusal::ObjectEnvironment(Box::new(record.clone()))),
                None => Box::new(RunRefusal::Fault(InternalFault::new(
                    "call",
                    "spine-function-call-has-no-protocol-slot-admission",
                ))),
            }
        }
        CallFailure::Fault(fault) => Box::new(RunRefusal::Fault(fault)),
        // `run` uses the checked interpreter, not a registered host body;
        // the public application facade returns body failures unchanged.
        CallFailure::Body(_) => unreachable!("spine run registers no host bodies"),
        // The admission worklist's stop: carried as the run's stop.
        CallFailure::Storage { stop, .. } => stop_refusal(exec, stop),
        CallFailure::Supplied(stop) => Box::new(RunRefusal::Supplied(stop)),
        CallFailure::UnsupportedHelper(stop) => Box::new(RunRefusal::UnsupportedHelper(stop)),
        // Every handle is the route's, which its caller may cancel: the
        // cancellation is carried, never a fault.
        CallFailure::Cancelled(cause) => Box::new(RunRefusal::Cancelled(cause)),
        // FR-296, FR-279: an unsupported entry or a reached prepare limit
        // reaches the outcome with its own catalog code.
        CallFailure::Unsupported(entry) => Box::new(RunRefusal::Unsupported(entry)),
        CallFailure::Limit(limit) => Box::new(RunRefusal::PrepareLimit(limit)),
    }
}

/// Resolve an FR-096 record's [`Locus`] over `sources`: a region locus
/// renders as the path and span of the one supplied source whose
/// reference equals the region's (FR-100). Every other locus shape is an
/// internal failure; a region naming no supplied source, or one the matching
/// source does not hold on UTF-8 boundaries, is
/// [`RunRefusal::SourceNotSupplied`] (FR-283 "Outputs").
pub(crate) fn resolve_locus(
    locus: &Locus,
    sources: &[Source],
) -> Result<CallLocus, Box<RunRefusal>> {
    let Locus::Region(region) = locus else {
        return Err(Box::new(RunRefusal::Fault(InternalFault::new(
            "spine-run",
            "locus-source-supplied",
        ))));
    };
    let unsupplied = || {
        Box::new(RunRefusal::SourceNotSupplied {
            reference: SourceIdentity::new(region.source().authority(), region.source().identity()),
            clause: None,
        })
    };
    let source = sources
        .iter()
        .find(|source| source.reference() == region.source())
        .ok_or_else(unsupplied)?;
    let span = source.render(region).ok_or_else(unsupplied)?;
    Ok(CallLocus {
        file: source.path().to_owned(),
        span,
    })
}

/// Build [`CallRefusal`] from a refusal's FR-096 record (when FR-096 built
/// one), its fallback catalog code (a family cause with no record), and its
/// location.
///
/// `record` is `None` with `fallback` also `None` only for a kernel refusal
/// with no catalog code; since [`convert_outcome`] never calls this for
/// `CheckedInvariant` (the only kernel refusal `kernel_refusal_record`
/// builds no record for), that combination cannot occur today. If it ever
/// did, it is an internal failure (FR-100 "Internal failure at S6a"), the
/// same typed fault [`CheckedInvariant`](Refusal::CheckedInvariant) itself
/// takes, never a panic.
fn convert_refusal(
    record: Option<RefusalRecord>,
    fallback: Option<CatalogCode>,
    location: Option<Location>,
    sources: &[Source],
) -> Result<CallRefusal, Box<RunRefusal>> {
    if let Some(record) = record {
        let locus = record
            .locus()
            .map(|locus| resolve_locus(locus, sources))
            .transpose()?;
        return Ok(CallRefusal::Record {
            code: record.code(),
            fields: record.fields().clone(),
            locus,
            location,
        });
    }
    let Some(code) = fallback else {
        return Err(Box::new(RunRefusal::Fault(InternalFault::new(
            "call",
            "kernel-refusal-with-no-record",
        ))));
    };
    Ok(CallRefusal::Family { code, location })
}

/// FR-100's outcome mapping, for every category `run` returns as `Ok`
/// (ADR-013 O-16). `CheckedInvariant` and a broken S6a invariant return
/// `Err(RunRefusal::Fault(_))` instead (FR-100 "Internal failure at S6a").
///
/// FR-063 seam: adding a `FamilyOutcome` variant with no arm here fails
/// `--cfg seam_probe` with `E0004`.
#[deny(clippy::wildcard_enum_match_arm)]
#[doc(hidden)]
pub fn convert_outcome(
    evaluation: filament_eval::Evaluation,
    graph: &SourceCheckedGraph,
    sources: &[Source],
    exec: &Exec,
) -> Result<CallOutcome, Box<RunRefusal>> {
    convert_outcome_resolving(evaluation, |location| graph.region(location), sources, exec)
}

/// [`convert_outcome`] with `resolve` mapping a location to its source region:
/// a checked graph's region, or none for a package read from its bytes.
#[deny(clippy::wildcard_enum_match_arm)]
#[doc(hidden)]
pub fn convert_outcome_resolving(
    evaluation: filament_eval::Evaluation,
    resolve: impl Fn(&Location) -> Option<fsl_foundation::source::provenance::SourceRegion>,
    sources: &[Source],
    exec: &Exec,
) -> Result<CallOutcome, Box<RunRefusal>> {
    let record = fsl_eval::value::refusal_record(
        &evaluation,
        resolve,
        &fsl_foundation::diagnostic::Spelling::new(exec.bounds(), exec.storage().budget()),
    )
    .map_err(|stop| stop_refusal(exec, stop))?;
    let filament_eval::Evaluation {
        outcome,
        location,
        stop: at,
        ..
    } = evaluation;
    match outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value))) => {
            Ok(CallOutcome::Completed(CallValue::Boolean(value)))
        }
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))) => {
            Ok(CallOutcome::Completed(CallValue::Integer(value)))
        }
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Reference(reference))) => {
            Ok(CallOutcome::Completed(CallValue::Reference(reference)))
        }
        // `select` admits only a function declared `Boolean` or an integer
        // type.
        FamilyOutcome::Evaluated(Outcome::Completed(_)) => Err(Box::new(RunRefusal::Fault(
            InternalFault::new("call", "boolean-or-integer-function-completes-that-kind"),
        ))),
        FamilyOutcome::Evaluated(Outcome::Stopped(stop)) => {
            let canonical = at.and_then(|at| at.canonical);
            convert_stop(stop, canonical, record, location, sources, exec)
        }
        FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) => {
            let fallback = cause.catalog_code();
            Ok(CallOutcome::Refused(convert_refusal(
                record,
                Some(fallback),
                location,
                sources,
            )?))
        }
        FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) => {
            Ok(CallOutcome::Undefined {
                reason: cause.undefined_record().reason.as_str(),
                location,
            })
        }
        FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)) => Ok(
            CallOutcome::FamilyIncomplete(fsl_eval::semantic_incomplete::snapshot(cause)),
        ),
        // FR-063: no arm for the probe variant under `--cfg seam_probe`
        // alone -- this crate's own seam over `FamilyOutcome` (mirroring
        // `execute::replay`'s). Do not add a catch-all to make it compile.
        #[cfg(seam_probe_spine_downstream)]
        FamilyOutcome::__SeamProbe => {
            unreachable!("never constructed outside the probe build")
        }
    }
}

/// FR-100's mapping of the kernel's stop: a refusal or an undefined result is
/// its own outcome; a cancellation, deadline, value, storage or search bound is
/// the incomplete outcome and never a verdict (R8: the observed cause is kept).
/// `canonical` is the evaluator's record of the stop: it says where the stop
/// arose, and the route's record says which setting and position it has.
fn convert_stop(
    stop: Stop,
    canonical: Option<fsl_foundation::stop_record::StopRecord>,
    record: Option<RefusalRecord>,
    location: Option<Location>,
    sources: &[Source],
    exec: &Exec,
) -> Result<CallOutcome, Box<RunRefusal>> {
    match stop {
        Stop::Semantic(SemanticStop::Refused(Refusal::CheckedInvariant { cause })) => {
            Err(Box::new(RunRefusal::Fault(InternalFault::from_kernel(
                "S6a",
                "checked-program-invariant",
                cause,
            ))))
        }
        Stop::Semantic(SemanticStop::Refused(_)) => Ok(CallOutcome::Refused(convert_refusal(
            record, None, location, sources,
        )?)),
        Stop::Semantic(SemanticStop::Undefined(reason)) => Ok(CallOutcome::Undefined {
            reason: kernel_undefined_reason(reason),
            location,
        }),
        stop @ Stop::Semantic(_) => Err(Box::new(RunRefusal::KernelStop(stop))),
        other => match exec.stop_record(other) {
            Ok(mut incomplete) => {
                if let Some(canonical) = canonical {
                    incomplete.location = canonical.location;
                    incomplete.call_stack = canonical.call_stack;
                    incomplete.steps = canonical.steps;
                }
                Ok(CallOutcome::Incomplete(CallIncomplete {
                    stop: *incomplete,
                    location,
                }))
            }
            Err(fsl_foundation::stop_record::NotAStop(stop)) => {
                Err(Box::new(RunRefusal::KernelStop(stop)))
            }
        },
    }
}

/// The `construct_name` FSL writes for `entry`: an operation is named by its
/// whole node, whose kernel `Debug` text omits the package and path; every
/// other construct keeps the name its payload gives.
#[must_use]
#[implements("FR-401-AC-11")]
pub fn untranslatable_construct_name(entry: &filament_eval::UnsupportedEntry) -> Option<String> {
    match &entry.cause {
        filament_eval::UnsupportedCause::Untranslatable {
            construct: filament_eval::UntranslatableConstruct::Operation(key),
            ..
        } => Some(fsl_foundation::identity_text::node_for_message(key)),
        _ => entry.payload().construct_name,
    }
}

#[cfg(test)]
mod fixtures;
#[cfg(test)]
pub(in crate::spine) mod tests;

/// A kernel stop met outside evaluation, as the run's refusal: a
/// cancellation is [`RunRefusal::Cancelled`]. A portable bound has a stop
/// record, and an original stop without a portable record stays typed.
pub(crate) fn stop_refusal(exec: &Exec, stop: Stop) -> Box<RunRefusal> {
    match stop {
        Stop::Cancelled { cause } => Box::new(RunRefusal::Cancelled(cause)),
        other => match exec.stop_record(other) {
            Ok(record) => Box::new(RunRefusal::Stopped(record)),
            Err(fsl_foundation::stop_record::NotAStop(stop)) => {
                Box::new(RunRefusal::KernelStop(stop))
            }
        },
    }
}

/// Builds a boxed spine refusal with its stage identity.
fn run_fault(stage: &'static str, invariant: &'static str) -> Box<RunRefusal> {
    Box::new(RunRefusal::Fault(crate::fault::identity(stage, invariant)))
}

/// Builds a temporal spine refusal.
#[doc(hidden)]
pub fn temporal_run(invariant: &'static str) -> Box<RunRefusal> {
    run_fault("temporal", invariant)
}

/// Builds a call spine refusal.
pub(crate) fn call_run(invariant: &'static str) -> Box<RunRefusal> {
    run_fault("call", invariant)
}

#[cfg(test)]
mod execution_tests;

#[cfg(test)]
mod argument_owner_tests;

#[cfg(test)]
mod driver_api_tests;

/// Check already evaluated clause arguments without a supplied wire form.
#[doc(hidden)]
#[implements("FR-650-AC-24")]
pub fn admit_evaluated_unit_bounds(
    bounds: &CompositeBounds,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    parameters: &[(String, ValueType)],
    arguments: &[Value],
    exec: &Exec,
) -> Result<(), Box<RunRefusal>> {
    admit_unit_bounds(bounds, types, parameters, arguments, None, exec)
}
