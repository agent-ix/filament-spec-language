// SPDX-License-Identifier: AGPL-3.0-or-later
//! The package-bound boundary between native and backend reference identities.

use crate::shared_wire::{
    identity_digits, identity_octets, write_reference_identities, TransitionIdentity,
};
use crate::task_transition::TaskTransitionTemplate;
use crate::written_operation::{OperationIdentities, WrittenOperation};
use crate::reference_budget::{CallerWork, NormalizationReferenceBudget, ReferenceResources};
use filament_contract_model::CheckedPackageV2;
use filament_exact::{
    Bounds, EffectiveId, Integer, ObjectId, ObjectReference, Stop, StorageBudget, StorageLease,
};
use filament_semantic_value::model_transition::{InvalidModelTransition, ModelTransition};
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{ModelKeyError, ModelSystem};
use fsl_package_base::CheckedPackage;
use fsl_package_read::reference_catalog::{ReferenceCatalog, ReferenceDeclaration};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::population::PopulationBinding;
use fsl_semantics::model::{intake::SelectedModels, key::PopulationKey};
use ix_trace_rs::implements;
use serde_json::{Map, Value};
use std::cell::RefCell;
mod json;
mod output;
mod source;
use source::Arguments;
pub mod refusal;
mod wire_ext;
pub use output::{
    with_model_output_context, ReferenceOutput, ReferenceOutputError, ReferenceOutputKind,
    TaskProductReferenceError, ZoneCertificateReferenceError, ZoneCertificateWireError,
};
pub use wire_ext::{DbmBoundExt, RationalObjectExt, StateLocusExt};
mod values;

/// Write the shared FR-181 typed canonical object-reference spelling.
///
/// A missing value means the native reference has no supported wire spelling.
#[implements("FR-628-AC-4", "FR-741-AC-7")]
pub(crate) fn typed_reference(reference: &ObjectReference) -> Option<Value> {
    let mut written = fsl_eval::simulation::model::value_json(&filament_exact::Value::Reference(
        reference.clone(),
    ))?;
    write_reference_identities(&mut written, "").ok()?;
    Some(written)
}

/// A task-product value has no wire spelling.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("the task-product value has no wire spelling")]
pub struct TaskProductWireError;

#[cfg(any(test, feature = "test-support"))]
/// Original scalar and carrier resource fixtures and their unit controls.
pub mod resource_tests;

#[cfg(test)]
#[path = "../../examples/config-version/spine_unit_data.rs"]
#[allow(
    dead_code,
    reason = "the shared model input is used with a scoped reference test unit"
)]
pub(crate) mod reference_fixture;

/// Semantic reasons a reference boundary refuses an input.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReferenceFailure {
    /// The closed typed wire grammar was violated.
    MalformedWire,
    /// The catalog does not belong to this runtime package and native model.
    ForeignCatalog,
    /// The package admitted no matching object declaration.
    UnknownDeclaration,
    /// Restoration requires an observation from the consuming model runtime.
    MissingObservation,
    /// The selected observation was produced by another runtime.
    ForeignObservation,
    /// The complete reference is absent from the selected admitted objects.
    UnknownObject,
    /// The reference universe does not belong to its admitted object type.
    IncompatibleUniverse,
    /// Hex spelling or decoded native nonempty UTF-8 identity is invalid.
    InvalidIdentity,
    /// No original population selection was retained by the producer.
    MissingPopulation,
    /// The selected population or admitted member does not match the reference.
    WrongPopulation,
    /// The caller's finite nesting policy cannot admit this input.
    DepthLimit,
}

/// A required owner helper absent from the nominated dependency cohort.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReferenceHelper {
    /// Caller-reserved construction of a canonical non-integer rational.
    RationalConstruction,
}

/// A typed boundary refusal with an RFC 6901 locus; resource causes are retained.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ReferenceCodecError {
    /// A scalar was validated, but its owner lacks the required bounded helper.
    #[error("reference helper {helper:?} unavailable at {pointer} ({tracking})")]
    HelperUnavailable {
        /// The unavailable owner operation.
        helper: ReferenceHelper,
        /// The provider tracking reference.
        tracking: &'static str,
        /// The scalar member that requires the helper.
        pointer: String,
    },
    /// The actual normalized declaration owner's cumulative work stopped.
    #[error("reference normalization stopped at {pointer}: {cause:?}")]
    Normalization {
        /// Original normalization work denial and real charge point.
        cause: fsl_semantics::model::accounting::NormalizationIncomplete,
        /// The reference being encoded.
        pointer: String,
    },
    /// A complete native identity copy stopped under the caller's bounds.
    #[error("reference identity copy stopped at {pointer}: {cause:?}")]
    IdentityCopy {
        /// The kernel stop, without display-text branching.
        cause: Stop,
        /// The reference being constructed.
        pointer: String,
    },
    /// The normalized model universe could not construct its native identity.
    #[error("reference universe construction stopped at {pointer}: {cause:?}")]
    Universe {
        /// The actual model-owned universe refusal.
        cause: fsl_semantics::model::normalize::UniverseIdentityError,
        /// The reference being constructed.
        pointer: String,
    },
    /// The actual model owner's reference admission refused construction.
    #[error("native reference admission refused at {pointer}: {cause:?}")]
    Native {
        /// Original model admission result, without display-text conversion.
        cause: fsl_semantics::model::observation::AdmissionFailure,
        /// The reference being admitted.
        pointer: String,
    },
    /// The native transition owner refused the restored canonical texts.
    #[error("native transition refused at {pointer}: {source}")]
    Transition {
        /// Original typed constructor refusal.
        source: InvalidModelTransition,
        /// The transition boundary being restored.
        pointer: String,
    },
    /// A structural or semantic reference condition.
    #[error("reference conversion {reason:?} at {pointer}")]
    Refused {
        /// Machine-readable condition, never recovered from display text.
        reason: ReferenceFailure,
        /// First offending member.
        pointer: String,
    },
    /// The original runtime budget or cancellation stopped conversion.
    #[error("reference conversion stopped at {pointer}: {source}")]
    Key {
        /// Original typed runtime refusal.
        source: ModelKeyError,
        /// Member whose next operation was denied.
        pointer: String,
    },
}

/// A codec borrowing the catalog and its actual admitted runtime owner.
pub struct ReferenceCodec<'c, 'm, 'r> {
    pub(crate) catalog: &'c ReferenceCatalog<'m>,
    pub(crate) runtime: ReferenceRuntime<'c, 'r>,
    observation: Option<&'c fsl_eval::simulation::model::StateObservation>,
}

/// One carrier conversion borrowing the authentic codec and caller's resources.
/// Nested carrier writers share this budget rather than creating fresh limits.
pub struct ReferenceScope<'s, 'c, 'm, 'r> {
    codec: &'s ReferenceCodec<'c, 'm, 'r>,
    pub(crate) scope: Scope<'s, 'm>,
    limits: filament_canonical::Limits,
    carrier_depth: usize,
}

impl TaskTransitionTemplate {
    /// Write both source arms with the original package-bound reference codec.
    ///
    /// # Errors
    /// Preserves typed reference, resource and cancellation failures.
    #[implements("FR-277-AC-14")]
    pub fn to_wire_with_references(
        &self,
        references: &mut ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Value, ReferenceCodecError> {
        references.encode_task_template(self)
    }

    /// Restore both source arms before constructing this native template.
    ///
    /// # Errors
    /// Preserves malformed-wire, reference, resource and cancellation failures.
    pub fn from_wire_with_references(
        value: &Value,
        references: &mut ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Self, ReferenceCodecError> {
        references.restore_task_template(value)
    }
}

impl ReferenceScope<'_, '_, '_, '_> {
    pub(crate) fn resource_poll(&mut self) -> Result<(), ReferenceCodecError> {
        self.scope.poll()
    }

    pub(crate) fn resource_at<T, E: From<ReferenceCodecError>>(
        &mut self,
        pointer: &str,
        action: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        let path = self.scope.text(pointer)?;
        let before = std::mem::replace(&mut self.scope.path, path);
        let result = action(self);
        self.scope.path = before;
        result
    }

    /// The rational `numerator / denominator`, reduced under the scope's
    /// bounds and storage.
    pub(crate) fn resource_rational(
        &mut self,
        numerator: &Integer,
        denominator: &Integer,
    ) -> Result<filament_exact::Rational, ReferenceCodecError> {
        self.scope.with_admission(|admission| {
            Ok(filament_exact::Rational::from_parts(
                numerator,
                denominator,
                admission.bounds,
                admission.storage,
            )?)
        })
    }

    /// Encode both source-transition arms of a task template with one catalog.
    /// State keys and native template identities are never changed.
    ///
    /// # Errors
    /// Retains reference failures, resource denial and cancellation.
    #[implements("FR-277-AC-14")]
    pub fn encode_task_template(
        &mut self,
        template: &TaskTransitionTemplate,
    ) -> Result<Value, ReferenceCodecError> {
        self.carrier(|references| references.encode_task_template_in(template))
    }

    #[implements("FR-277-AC-14")]
    fn encode_task_template_in(
        &mut self,
        template: &TaskTransitionTemplate,
    ) -> Result<Value, ReferenceCodecError> {
        let mut out = Map::new();
        for (name, text) in [
            ("type", "task-transition-template"),
            (
                "action",
                crate::task_transition::action_name(template.action),
            ),
            ("taskset", template.task_set.as_str()),
            ("task", template.task.as_str()),
        ] {
            let value = Value::String(self.scope.member(name, |s| s.text(text))?);
            self.scope.put(&mut out, name, value)?;
        }
        for (name, number) in [("job_rank", template.job_rank), ("slot", template.slot)] {
            self.scope.member(name, |s| s.count(number))?;
            self.scope.put(&mut out, name, Value::from(number))?;
        }
        if let Some(priority) = template.priority {
            self.scope.member("priority", |s| s.count(priority))?;
            self.scope
                .put(&mut out, "priority", Value::from(priority))?;
        }
        let release = self.task_transition_at("release", &template.release)?;
        self.scope.put(&mut out, "release", release)?;
        let source = match &template.source_transition {
            Some(source) => self.task_transition_at("source_transition", source)?,
            None => Value::Null,
        };
        self.scope.put(&mut out, "source_transition", source)?;
        Ok(Value::Object(out))
    }

    #[implements("FSpec-FR-418-AC-23")]
    fn task_transition_at(
        &mut self,
        name: &str,
        transition: &ModelTransition,
    ) -> Result<Value, ReferenceCodecError> {
        self.scope.member(name, |scope| {
            self.codec
                .encode_transition_in(transition, scope, Arguments::Source)
        })
    }

    /// Restore both task source arms before constructing the native template.
    /// This checks wire identity, not task membership or enabledness.
    ///
    /// # Errors
    /// Refuses malformed metadata and retains all reference/resource failures.
    pub fn restore_task_template(
        &mut self,
        value: &Value,
    ) -> Result<TaskTransitionTemplate, ReferenceCodecError> {
        let fields: &[&str] = if value.get("priority").is_some() {
            &[
                "type",
                "action",
                "taskset",
                "task",
                "job_rank",
                "slot",
                "release",
                "source_transition",
                "priority",
            ]
        } else {
            &[
                "type",
                "action",
                "taskset",
                "task",
                "job_rank",
                "slot",
                "release",
                "source_transition",
            ]
        };
        let map = self.scope.closed(value, fields)?;
        self.scope.member("type", |s| {
            let tag = s.string(&map["type"])?;
            if s.equal_text(tag, "task-transition-template")? {
                Ok(())
            } else {
                Err(s.fail(ReferenceFailure::MalformedWire))
            }
        })?;
        let action = self.scope.member("action", |s| {
            let text = s.string(&map["action"])?;
            for (name, action) in crate::task_transition::ACTIONS {
                if s.equal_text(text, name)? {
                    return Ok(action);
                }
            }
            Err(s.fail(ReferenceFailure::MalformedWire))
        })?;
        let task_set = self.scope.member("taskset", |s| {
            let text = s.string(&map["taskset"])?;
            s.text(text)
        })?;
        let task = self.scope.member("task", |s| {
            let text = s.string(&map["task"])?;
            s.text(text)
        })?;
        let job_rank = self
            .scope
            .member("job_rank", |s| s.read_count(&map["job_rank"]))?;
        let slot = self.scope.member("slot", |s| s.read_count(&map["slot"]))?;
        let priority = map
            .get("priority")
            .map(|value| self.scope.member("priority", |s| s.read_count(value)))
            .transpose()?;
        let release = self.restore_task_at("release", &map["release"])?;
        let source_transition = if map["source_transition"].is_null() {
            None
        } else {
            Some(self.restore_task_at("source_transition", &map["source_transition"])?)
        };
        Ok(TaskTransitionTemplate {
            action,
            task_set,
            task,
            job_rank,
            slot,
            release,
            source_transition,
            priority,
        })
    }

    #[implements("FSpec-FR-418-AC-23")]
    fn restore_task_at(
        &mut self,
        name: &str,
        value: &Value,
    ) -> Result<ModelTransition, ReferenceCodecError> {
        self.scope.member(name, |scope| {
            scope.member("operation", |s| s.string(&value["operation"]).map(drop))?;
            self.codec
                .restore_transition_in(value, scope, self.limits, Arguments::Source)
        })
    }

    /// Encode a native transition, a source arm included, with `operation`
    /// spelled by FR-120's one writer rule.
    ///
    /// # Errors
    /// Retains the codec's typed identity, resource and cancellation failures.
    #[implements("FR-277-AC-14")]
    pub fn encode_transition(
        &mut self,
        value: &ModelTransition,
    ) -> Result<Value, ReferenceCodecError> {
        self.carrier(|references| {
            references
                .codec
                .encode_transition_in(value, &mut references.scope, Arguments::Typed)
        })
    }

    /// Restore native canonical values before transition construction.
    ///
    /// # Errors
    /// Refuses malformed identities and retains resource/cancellation failures.
    pub fn restore_transition(
        &mut self,
        value: &Value,
    ) -> Result<ModelTransition, ReferenceCodecError> {
        self.codec
            .restore_transition_in(value, &mut self.scope, self.limits, Arguments::Typed)
    }

    /// Restore a task-source arm; its operation must be a string.
    ///
    /// # Errors
    /// Refuses other operation arms and retains all reference refusals.
    #[implements("FSpec-FR-418-AC-23")]
    pub fn restore_task_transition(
        &mut self,
        value: &Value,
    ) -> Result<ModelTransition, ReferenceCodecError> {
        self.scope
            .member("operation", |s| s.string(&value["operation"]).map(drop))?;
        self.codec
            .restore_transition_in(value, &mut self.scope, self.limits, Arguments::Source)
    }
}

/// Internal operations on [`ReferenceScope`] used by higher replay layers.
#[doc(hidden)]
pub trait ReferenceScopeExt: Sized {
    /// The canonical identity ceiling and the caller's route bounds and storage.
    fn resource_identity(
        &self,
    ) -> (
        filament_semantic_value::identity_limits::IdentityLimits,
        &Bounds,
        &StorageBudget,
    );
    fn resource_key_error(&mut self, error: ModelKeyError) -> ReferenceCodecError;
    /// Complete one outer canonical admission before retaining the carrier.
    fn retain_carrier<E: From<ReferenceCodecError>>(
        &mut self,
        build: impl FnOnce(&mut Self) -> Result<Value, E>,
    ) -> Result<ReferenceOutput, E>;
    fn resource_work(&mut self, units: usize) -> Result<(), ReferenceCodecError>;
    fn resource_reserve(&mut self, bytes: usize) -> Result<(), ReferenceCodecError>;
    fn resource_text(&mut self, text: &str) -> Result<String, ReferenceCodecError>;
    fn resource_put(
        &mut self,
        map: &mut Map<String, Value>,
        name: &str,
        value: Value,
    ) -> Result<(), ReferenceCodecError>;
    fn resource_json(&mut self, value: &Value) -> Result<Value, ReferenceCodecError>;
    fn resource_vec<T>(&mut self, len: usize) -> Result<Vec<T>, ReferenceCodecError>;
    fn resource_overflow(&mut self) -> ReferenceCodecError;
    fn resource_allocation(&mut self, bytes: usize) -> ReferenceCodecError;
    fn resource_member<T, E: From<ReferenceCodecError>>(
        &mut self,
        name: &str,
        action: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E>;
    fn resource_suffix<T, E: From<ReferenceCodecError>>(
        &mut self,
        pointer: &str,
        action: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E>;
    fn resource_integer(&mut self, text: &str) -> Result<Option<Integer>, ReferenceCodecError>;
    fn resource_decimal(&mut self, value: &Integer) -> Result<String, ReferenceCodecError>;
    fn resource_clock_name(
        &mut self,
        source: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
        place: usize,
    ) -> Result<String, ReferenceCodecError>;
    fn resource_add(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Result<Integer, ReferenceCodecError>;
    fn resource_half(&mut self, even: &Integer) -> Result<Integer, ReferenceCodecError>;
    fn resource_compare(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Result<std::cmp::Ordering, ReferenceCodecError>;
    /// Finish only the outer carrier through the caller's canonical writer.
    /// Nested builders retain the original work/storage budget without emitting
    /// a second root. Reusing the scope starts another independent byte check.
    fn carrier<E: From<ReferenceCodecError>>(
        &mut self,
        build: impl FnOnce(&mut Self) -> Result<Value, E>,
    ) -> Result<Value, E>;
}

impl ReferenceScopeExt for ReferenceScope<'_, '_, '_, '_> {
    #[implements("FR-230-AC-78")]
    fn resource_identity(
        &self,
    ) -> (
        filament_semantic_value::identity_limits::IdentityLimits,
        &Bounds,
        &StorageBudget,
    ) {
        (
            filament_semantic_value::identity_limits::IdentityLimits {
                input_bytes: self.limits.max_bytes(),
            },
            self.scope.bounds,
            self.scope.storage,
        )
    }
    #[implements("FR-230-AC-78")]
    fn resource_key_error(&mut self, error: ModelKeyError) -> ReferenceCodecError {
        self.scope.stopped(error)
    }
    #[implements("FR-277-AC-14")]
    fn retain_carrier<E: From<ReferenceCodecError>>(
        &mut self,
        build: impl FnOnce(&mut Self) -> Result<Value, E>,
    ) -> Result<ReferenceOutput, E> {
        // Even a nested writer must pay for a separately retained carrier.
        let depth = std::mem::take(&mut self.carrier_depth);
        let value = self.carrier(build);
        self.carrier_depth = depth;
        self.retain_value(value?).map_err(Into::into)
    }

    fn resource_work(&mut self, units: usize) -> Result<(), ReferenceCodecError> {
        self.scope.work(units)
    }
    fn resource_reserve(&mut self, bytes: usize) -> Result<(), ReferenceCodecError> {
        self.scope.reserve(bytes)
    }
    fn resource_text(&mut self, text: &str) -> Result<String, ReferenceCodecError> {
        self.scope.text(text)
    }
    fn resource_put(
        &mut self,
        map: &mut Map<String, Value>,
        name: &str,
        value: Value,
    ) -> Result<(), ReferenceCodecError> {
        self.scope.put(map, name, value)
    }
    fn resource_json(&mut self, value: &Value) -> Result<Value, ReferenceCodecError> {
        self.scope.json(value, 0)
    }
    fn resource_vec<T>(&mut self, len: usize) -> Result<Vec<T>, ReferenceCodecError> {
        let bytes = len
            .checked_mul(size_of::<T>())
            .ok_or_else(|| self.scope.stopped(ModelKeyError::SizeOverflow))?;
        self.scope.reserve(bytes)?;
        let mut values = Vec::new();
        values
            .try_reserve_exact(len)
            .map_err(|_| self.scope.allocation(bytes))?;
        Ok(values)
    }
    fn resource_overflow(&mut self) -> ReferenceCodecError {
        self.scope.stopped(ModelKeyError::SizeOverflow)
    }
    fn resource_allocation(&mut self, bytes: usize) -> ReferenceCodecError {
        self.scope.allocation(bytes)
    }
    fn resource_member<T, E: From<ReferenceCodecError>>(
        &mut self,
        name: &str,
        action: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        let before = self.scope.enter_member(name)?;
        let result = action(self);
        if result.is_ok() {
            self.scope.path.truncate(before);
        }
        result
    }
    fn resource_suffix<T, E: From<ReferenceCodecError>>(
        &mut self,
        pointer: &str,
        action: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<T, E> {
        let before = self.scope.path.len();
        self.scope.work(pointer.len())?;
        self.scope.reserve(pointer.len())?;
        self.scope
            .path
            .try_reserve_exact(pointer.len())
            .map_err(|_| self.scope.allocation(pointer.len()))?;
        self.scope.path.push_str(pointer);
        let result = action(self);
        if result.is_ok() {
            self.scope.path.truncate(before);
        }
        result
    }
    fn resource_integer(&mut self, text: &str) -> Result<Option<Integer>, ReferenceCodecError> {
        self.scope.with_admission(|admission| {
            match Integer::parse_canonical(text, admission.bounds, admission.storage) {
                Ok(integer) => Ok(Some(integer)),
                Err(Stop::Semantic(_)) => Ok(None),
                Err(stop) => Err(ModelKeyError::Stopped(stop)),
            }
        })
    }
    fn resource_decimal(&mut self, value: &Integer) -> Result<String, ReferenceCodecError> {
        let decimal = self.scope.with_admission(|admission| {
            value
                .to_decimal_text(admission.bounds, admission.storage)
                .map_err(ModelKeyError::Stopped)
        })?;
        self.scope.text(decimal.as_str())
    }
    fn resource_clock_name(
        &mut self,
        source: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
        place: usize,
    ) -> Result<String, ReferenceCodecError> {
        let limits = self.limits;
        let bytes = self.scope.with_admission(|admission| {
            admission.encoded(limits, |writer| source.encode_clock_place(place, writer))
        })?;
        Ok(String::from_utf8(bytes).expect("canonical JSON is UTF-8"))
    }
    fn resource_add(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Result<Integer, ReferenceCodecError> {
        self.scope.with_admission(|admission| {
            match filament_exact::evaluate_integer_arithmetic(
                filament_exact::IntegerArithmetic::Add(left, right),
                None,
                admission.bounds,
                admission.storage,
            ) {
                filament_exact::Outcome::Completed(sum) => Ok(sum),
                filament_exact::Outcome::Stopped(stop) => Err(ModelKeyError::Stopped(stop)),
            }
        })
    }
    fn resource_half(&mut self, even: &Integer) -> Result<Integer, ReferenceCodecError> {
        self.scope.with_admission(|admission| {
            let two = Integer::from(2_u64);
            let half = filament_exact::Rational::from_parts(
                even,
                &two,
                admission.bounds,
                admission.storage,
            )?;
            if !half.is_integer() {
                return Err(ModelKeyError::Unsupported("half of an odd integer"));
            }
            Ok(half
                .numerator()
                .checked_copy(admission.bounds, admission.storage)?)
        })
    }
    fn resource_compare(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Result<std::cmp::Ordering, ReferenceCodecError> {
        let limbs = left
            .magnitude_bits()
            .max(right.magnitude_bits())
            .div_ceil(32)
            .max(1);
        let units =
            usize::try_from(limbs).map_err(|_| self.scope.stopped(ModelKeyError::SizeOverflow))?;
        self.scope.work(units)?;
        Ok(left.cmp(right))
    }
    #[implements("FR-277-AC-14")]
    fn carrier<E: From<ReferenceCodecError>>(
        &mut self,
        build: impl FnOnce(&mut Self) -> Result<Value, E>,
    ) -> Result<Value, E> {
        let depth = self.carrier_depth;
        self.carrier_depth = depth
            .checked_add(1)
            .ok_or_else(|| self.scope.stopped(ModelKeyError::SizeOverflow))?;
        let result = build(self);
        self.carrier_depth = depth;
        let mut value = json::DeepJson(Some(result?));
        if depth == 0 {
            let limits = self.limits;
            self.scope.with_admission(|admission| {
                admission.canonical(value.0.as_ref().expect("completed carrier"), limits)
            })?;
        }
        Ok(value.0.take().expect("completed carrier"))
    }
}

test_support_public!(pub(crate),
/// The original model or call runtime used for reference conversion.
enum ReferenceRuntime<'c, 'r> {
    /// A selected model with its actual runtime input.
    Model(&'c ModelSystem<'r>),
    /// A call's admitted object environment.
    Call(&'c ObjectEnvironment),
}
);

test_support_public!(pub(crate),
/// The operation for which a reference is being projected.
#[derive(Clone, Copy)]
enum ReferencePurpose {
    /// Encode a native reference into its public representation.
    Encode,
    /// Encode a reference specifically for its wire carrier.
    EncodeWire,
    /// Restore a wire reference into its native owner.
    Restore,
    /// Inspect the reference supplied by a backend.
    InspectBackend,
}
);

test_support_public!(pub(crate),
/// Original scalar resources and member locus shared by nested conversion.
struct Scope<'a, 'n> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    held: RefCell<Option<StorageLease>>,
    charge: Option<NormalizationReferenceBudget<'a>>,
    work: Option<CallerWork<'a>>,
    path: String,
    max_depth: usize,
    normalization_owner: Option<&'n fsl_semantics::model::intake::NormalizedModel>,
}
);

impl Scope<'_, '_> {
    fn count(&mut self, number: u64) -> Result<(), ReferenceCodecError> {
        self.work(1)?;
        if number > 9_007_199_254_740_991 {
            return Err(self.fail(ReferenceFailure::MalformedWire));
        }
        Ok(())
    }

    fn read_count(&mut self, value: &Value) -> Result<u64, ReferenceCodecError> {
        let number = value
            .as_u64()
            .ok_or_else(|| self.fail(ReferenceFailure::MalformedWire))?;
        self.count(number)?;
        Ok(number)
    }
    fn json(&mut self, value: &Value, depth: usize) -> Result<Value, ReferenceCodecError> {
        if depth > self.max_depth {
            return Err(self.fail(ReferenceFailure::DepthLimit));
        }
        let remaining = self.max_depth - depth;
        match self.with_admission(|admission| admission.borrowed_json(value, remaining)) {
            Err(ReferenceCodecError::Key {
                source: ModelKeyError::Unsupported(json::DEPTH),
                ..
            }) => Err(self.fail(ReferenceFailure::DepthLimit)),
            other => other,
        }
    }
    fn same_json(&mut self, left: &Value, right: &Value) -> Result<bool, ReferenceCodecError> {
        let mut pending = Vec::new();
        values::push(self, &mut pending, (left, right))?;
        while let Some((left, right)) = pending.pop() {
            self.work(1)?;
            match (left, right) {
                (Value::String(left), Value::String(right)) => {
                    if !self.equal_text(left, right)? {
                        return Ok(false);
                    }
                }
                (Value::Array(left), Value::Array(right)) if left.len() == right.len() => {
                    for pair in left.iter().zip(right).rev() {
                        values::push(self, &mut pending, pair)?;
                    }
                }
                (Value::Object(left), Value::Object(right)) if left.len() == right.len() => {
                    for ((left_name, left), (right_name, right)) in left.iter().zip(right).rev() {
                        if !self.equal_text(left_name, right_name)? {
                            return Ok(false);
                        }
                        values::push(self, &mut pending, (left, right))?;
                    }
                }
                (Value::Null, Value::Null) => {}
                (Value::Bool(left), Value::Bool(right)) if left == right => {}
                (Value::Number(left), Value::Number(right)) if left == right => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    fn validate_effective(&mut self, mut value: &Value) -> Result<(), ReferenceCodecError> {
        for _ in 0..=self.max_depth {
            self.work(1)?;
            let map = self.closed(value, &["original", "owner_effective_type"])?;
            let key = self.closed(&map["original"], &["package", "node"])?;
            let package = self.string(&key["package"])?;
            let node = self.string(&key["node"])?;
            self.work(package.len())?;
            self.work(node.len())?;
            if package.is_empty() || node.is_empty() {
                return Err(self.fail(ReferenceFailure::MalformedWire));
            }
            value = &map["owner_effective_type"];
            if value.is_null() {
                return Ok(());
            }
        }
        Err(self.fail(ReferenceFailure::DepthLimit))
    }
    fn fail(&mut self, reason: ReferenceFailure) -> ReferenceCodecError {
        ReferenceCodecError::Refused {
            reason,
            pointer: std::mem::take(&mut self.path),
        }
    }

    fn stopped(&mut self, source: ModelKeyError) -> ReferenceCodecError {
        ReferenceCodecError::Key {
            source,
            pointer: std::mem::take(&mut self.path),
        }
    }

    fn allocation(&mut self, requested: usize) -> ReferenceCodecError {
        self.stopped(ModelKeyError::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        ))
    }

    fn poll(&mut self) -> Result<(), ReferenceCodecError> {
        self.bounds
            .poll()
            .map_err(|stop| self.stopped(ModelKeyError::Stopped(stop)))
    }

    fn work(&mut self, units: usize) -> Result<(), ReferenceCodecError> {
        self.poll()?;
        let units = u64::try_from(units).map_err(|_| self.stopped(ModelKeyError::SizeOverflow))?;
        if let Some(owner) = self.normalization_owner {
            owner
                .charge_reference_work(
                    fsl_semantics::model::accounting::NormalizationChargePoint::ReferenceResult,
                    units,
                )
                .map_err(|cause| ReferenceCodecError::Normalization {
                    cause,
                    pointer: std::mem::take(&mut self.path),
                })?;
        }
        if let Some(charge) = self.charge {
            charge
                .charge(units)
                .map_err(|cause| ReferenceCodecError::Normalization {
                    cause,
                    pointer: std::mem::take(&mut self.path),
                })?;
        }
        if let Some(work) = self.work {
            if !work(units) {
                return Err(self.stopped(ModelKeyError::Unsupported(CALLER_WORK_REFUSED)));
            }
        }
        self.poll()
    }

    fn with_admission<T>(
        &mut self,
        action: impl FnOnce(&Admission<'_>) -> Result<T, ModelKeyError>,
    ) -> Result<T, ReferenceCodecError> {
        let admission = Admission::new(
            self.bounds,
            self.storage,
            &self.held,
            self.normalization_owner,
            self.charge,
        )
        .with_work(self.work);
        let result = action(&admission);
        let normalization = admission.normalization_failure.borrow_mut().take();
        let result = admission.finish(result);
        if let Some(cause) = normalization {
            return Err(ReferenceCodecError::Normalization {
                cause,
                pointer: std::mem::take(&mut self.path),
            });
        }
        result.map_err(|error| self.stopped(error))
    }

    fn reserve(&mut self, bytes: usize) -> Result<(), ReferenceCodecError> {
        self.reserve_key(bytes).map_err(|error| self.stopped(error))
    }

    fn reserve_key(&mut self, bytes: usize) -> Result<(), ModelKeyError> {
        self.bounds.poll()?;
        hold(&self.held, self.storage, bytes)?;
        Ok(())
    }

    fn text(&mut self, text: &str) -> Result<String, ReferenceCodecError> {
        self.work(text.len())?;
        self.reserve(text.len())?;
        let mut owned = String::new();
        owned
            .try_reserve_exact(text.len())
            .map_err(|_| self.allocation(text.len()))?;
        owned.push_str(text);
        Ok(owned)
    }

    fn member<T>(
        &mut self,
        name: &str,
        f: impl FnOnce(&mut Self) -> Result<T, ReferenceCodecError>,
    ) -> Result<T, ReferenceCodecError> {
        let before = self.enter_member(name)?;
        let result = f(self);
        if result.is_ok() {
            self.path.truncate(before);
        }
        result
    }

    fn enter_member(&mut self, name: &str) -> Result<usize, ReferenceCodecError> {
        let before = self.path.len();
        let additional = name
            .len()
            .checked_mul(2)
            .and_then(|n| n.checked_add(1))
            .ok_or_else(|| self.stopped(ModelKeyError::SizeOverflow))?;
        self.work(name.len())?;
        self.reserve(additional)?;
        self.path
            .try_reserve_exact(additional)
            .map_err(|_| self.allocation(additional))?;
        self.path.push('/');
        for c in name.chars() {
            match c {
                '~' => self.path.push_str("~0"),
                '/' => self.path.push_str("~1"),
                c => self.path.push(c),
            }
        }
        Ok(before)
    }

    fn array(&mut self, len: usize) -> Result<Vec<Value>, ReferenceCodecError> {
        let bytes = len
            .checked_mul(size_of::<Value>())
            .ok_or_else(|| self.stopped(ModelKeyError::SizeOverflow))?;
        self.reserve(bytes)?;
        let mut values = Vec::new();
        values
            .try_reserve_exact(len)
            .map_err(|_| self.allocation(bytes))?;
        Ok(values)
    }

    fn put(
        &mut self,
        map: &mut Map<String, Value>,
        key: &str,
        value: Value,
    ) -> Result<(), ReferenceCodecError> {
        let mut value = json::DeepJson(Some(value));
        // serde_json's map has no fallible reserve API. Account its node and
        // key before insertion, including tree linkage capacity.
        self.reserve(size_of::<(String, Value)>().saturating_mul(4))?;
        let key = self.text(key)?;
        map.insert(key, value.0.take().expect("admitted member value"));
        Ok(())
    }

    fn equal_text(&mut self, left: &str, right: &str) -> Result<bool, ReferenceCodecError> {
        self.work(left.len().max(right.len()))?;
        Ok(left == right)
    }

    fn closed<'v>(
        &mut self,
        value: &'v Value,
        fields: &[&str],
    ) -> Result<&'v Map<String, Value>, ReferenceCodecError> {
        let Some(map) = value.as_object() else {
            return Err(self.fail(ReferenceFailure::MalformedWire));
        };
        self.work(map.len())?;
        if map.len() != fields.len() {
            return Err(self.fail(ReferenceFailure::MalformedWire));
        }
        for name in map.keys() {
            let comparisons = name
                .len()
                .checked_mul(fields.len())
                .ok_or_else(|| self.stopped(ModelKeyError::SizeOverflow))?;
            self.work(comparisons)?;
        }
        if fields.iter().any(|name| !map.contains_key(*name)) {
            return Err(self.fail(ReferenceFailure::MalformedWire));
        }
        Ok(map)
    }

    fn string<'v>(&mut self, value: &'v Value) -> Result<&'v str, ReferenceCodecError> {
        value
            .as_str()
            .ok_or_else(|| self.fail(ReferenceFailure::MalformedWire))
    }

    /// The shared identity spelling, admitted against this scope's budget.
    fn hex_encode(&mut self, input: &str) -> Result<String, ReferenceCodecError> {
        let Some(digits) = identity_digits(input) else {
            return Err(self.fail(ReferenceFailure::InvalidIdentity));
        };
        let len = input
            .len()
            .checked_mul(2)
            .ok_or_else(|| self.stopped(ModelKeyError::SizeOverflow))?;
        self.work(len)?;
        self.reserve(len)?;
        let mut out = String::new();
        out.try_reserve_exact(len)
            .map_err(|_| self.allocation(len))?;
        out.extend(digits);
        Ok(out)
    }

    /// The shared identity reader, admitted against this scope's budget.
    fn hex_decode(&mut self, input: &str) -> Result<String, ReferenceCodecError> {
        self.work(input.len())?;
        let Some(octets) = identity_octets(input) else {
            return Err(self.fail(ReferenceFailure::InvalidIdentity));
        };
        self.reserve(input.len() / 2)?;
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(input.len() / 2)
            .map_err(|_| self.allocation(input.len() / 2))?;
        bytes.extend(octets);
        String::from_utf8(bytes).map_err(|_| self.fail(ReferenceFailure::InvalidIdentity))
    }

    fn effective_matches(
        &mut self,
        value: &Value,
        effective: &EffectiveId,
    ) -> Result<bool, ReferenceCodecError> {
        let mut value = value;
        for original in effective.owner_chain().iter().rev() {
            self.work(1)?;
            let map = self.closed(value, &["original", "owner_effective_type"])?;
            let key = self.closed(&map["original"], &["package", "node"])?;
            let package = self.string(&key["package"])?;
            let node = self.string(&key["node"])?;
            if !self.equal_text(package, original.package())?
                || !self.equal_text(node, original.node())?
            {
                return Ok(false);
            }
            value = &map["owner_effective_type"];
        }
        Ok(value.is_null())
    }

    #[implements("FSpec-FR-181-AC-21")]
    fn effective_json(&mut self, effective: &EffectiveId) -> Result<Value, ReferenceCodecError> {
        if effective.owner_chain().len() > self.max_depth {
            return Err(self.fail(ReferenceFailure::DepthLimit));
        }
        let mut owner = Value::Null;
        for original in effective.owner_chain() {
            self.work(1)?;
            let mut key = Map::new();
            let package = Value::String(self.text(original.package())?);
            let node = Value::String(self.text(original.node())?);
            self.put(&mut key, "package", package)?;
            self.put(&mut key, "node", node)?;
            let mut map = Map::new();
            self.put(&mut map, "original", Value::Object(key))?;
            self.put(&mut map, "owner_effective_type", owner)?;
            owner = Value::Object(map);
        }
        Ok(owner)
    }

    // Validate structural nodes iteratively; JSON copying uses the shared stack.
    fn node(&mut self, value: &Value, depth: usize) -> Result<Value, ReferenceCodecError> {
        let mut pending = Vec::new();
        values::push(self, &mut pending, (value, depth))?;
        while let Some((value, depth)) = pending.pop() {
            self.work(1)?;
            if depth > self.max_depth {
                return Err(self.fail(ReferenceFailure::DepthLimit));
            }
            let map = self.closed(value, &["package", "path", "ordinal"])?;
            let package = self.string(&map["package"])?;
            self.work(package.len())?;
            if package.is_empty()
                || map["ordinal"]
                    .as_u64()
                    .filter(|n| *n <= 9_007_199_254_740_991)
                    .is_none()
            {
                return Err(self.fail(ReferenceFailure::MalformedWire));
            }
            let segments = map["path"]
                .as_array()
                .filter(|path| !path.is_empty())
                .ok_or_else(|| self.fail(ReferenceFailure::MalformedWire))?;
            for segment in segments.iter().rev() {
                match segment {
                    Value::String(text) => self.work(text.len())?,
                    Value::Object(_) => {
                        values::push(self, &mut pending, (segment, depth.saturating_add(1)))?
                    }
                    _ => return Err(self.fail(ReferenceFailure::MalformedWire)),
                }
            }
        }
        self.with_admission(|admission| admission.borrowed_json(value, usize::MAX))
    }
}

impl<'c, 'm, 'r> ReferenceCodec<'c, 'm, 'r> {
    /// Borrow one shared resource scope for a nested external carrier.
    /// `max_depth` is the caller's limit; `usize::MAX` means no depth limit.
    pub fn scope<'s>(
        &'s self,
        resources: ReferenceResources<'s>,
        max_depth: usize,
        limits: filament_canonical::Limits,
    ) -> ReferenceScope<'s, 'c, 'm, 'r> {
        ReferenceScope {
            codec: self,
            scope: Scope {
                bounds: resources.bounds,
                storage: resources.storage,
                held: RefCell::new(None),
                charge: resources.charge,
                work: resources.work,
                normalization_owner: None,
                path: String::new(),
                max_depth,
            },
            limits,
            carrier_depth: 0,
        }
    }
    fn native_reference(
        &self,
        declaration: &ReferenceDeclaration<'_>,
        object: &str,
        scope: &mut Scope<'_, '_>,
    ) -> Result<ObjectReference, ReferenceCodecError> {
        // Account the model-owned declaring/type lookup and its subsequent
        // reference construction before invoking the allocating owner method.
        if let ReferenceRuntime::Model(system) = &self.runtime {
            system
                .reference_model()
                .reference_components_with_work(declaration.key(), &mut |units| {
                    let units = usize::try_from(units)
                        .ok()
                        .and_then(|n| n.checked_mul(2))
                        .ok_or_else(|| scope.stopped(ModelKeyError::SizeOverflow))?;
                    scope.work(units)
                })?
                .ok_or_else(|| scope.fail(ReferenceFailure::UnknownDeclaration))?;
        }
        let owner_storage = size_of::<ObjectReference>()
            .checked_mul(16)
            .ok_or_else(|| scope.stopped(ModelKeyError::SizeOverflow))?;
        scope.reserve(owner_storage)?;
        let model_runtime = matches!(&self.runtime, ReferenceRuntime::Model(_));
        for original in declaration.effective().owner_chain() {
            scope.work(original.package().len())?;
            scope.work(original.node().len())?;
            if model_runtime {
                scope.reserve(size_of::<filament_exact::OriginalDeclarationKey>())?;
                scope.reserve(original.package().len())?;
                scope.reserve(original.node().len())?;
            }
        }
        let root = declaration
            .universe()
            .root_types
            .first()
            .ok_or_else(|| scope.fail(ReferenceFailure::IncompatibleUniverse))?
            .original();
        scope.work(root.package().len())?;
        scope.work(root.node().len())?;
        scope.reserve(root.package().len())?;
        scope.reserve(root.node().len())?;
        if model_runtime {
            scope.work(object.len())?;
            scope.reserve(object.len())?;
        }
        let result = match &self.runtime {
            ReferenceRuntime::Model(system) => system
                .reference_model()
                .object_reference(declaration.key(), object, scope.bounds, scope.storage)
                .map_err(|cause| ReferenceCodecError::Native {
                cause,
                pointer: std::mem::take(&mut scope.path),
            })?,
            ReferenceRuntime::Call(_) => {
                let (bounds, storage) = (scope.bounds, scope.storage);
                let copy_stop = |path: &mut String, cause| ReferenceCodecError::IdentityCopy {
                    cause,
                    pointer: std::mem::take(path),
                };
                // The kernel effective identity shares its owner chain.
                let effective = declaration.effective().clone();
                let universe = match declaration.universe().identity(bounds, storage) {
                    Ok(universe) => universe,
                    Err(fsl_semantics::model::normalize::UniverseIdentityError::Stopped(stop)) => {
                        return Err(copy_stop(&mut scope.path, stop))
                    }
                    Err(cause) => {
                        return Err(ReferenceCodecError::Universe {
                            cause,
                            pointer: std::mem::take(&mut scope.path),
                        })
                    }
                };
                let text = scope.text(object)?;
                let object = match ObjectId::construct(text, bounds, storage) {
                    Ok(object) => object,
                    Err(filament_exact::Stop::Semantic(_)) => {
                        return Err(scope.fail(ReferenceFailure::InvalidIdentity))
                    }
                    Err(stop) => return Err(copy_stop(&mut scope.path, stop)),
                };
                ObjectReference::construct(universe, effective, object, bounds, storage)
                    .map_err(|stop| copy_stop(&mut scope.path, stop))?
            }
        };
        scope.poll()?;
        Ok(result)
    }
    #[ix_trace_rs::string_edge]
    fn value_with_children(
        &self,
        value: &Value,
        purpose: ReferencePurpose,
        _depth: usize,
        scope: &mut Scope<'_, 'm>,
        children: &mut impl Iterator<Item = Value>,
    ) -> Result<Value, ReferenceCodecError> {
        let kind = value
            .get("type")
            .and_then(Value::as_str)
            .ok_or_else(|| scope.fail(ReferenceFailure::MalformedWire))?;
        if kind == "reference" {
            return self.reference_for(value, purpose, scope);
        }
        let fields: &[&str] = match kind {
            "null" => &["type"],
            "boolean" | "integer" | "text" | "string" | "option" | "uuid" | "bytes"
            | "json_object" => &["type", "value"],
            "timestamp" => &["type", "nanoseconds"],
            "float32" | "float64" => &["type", "bits"],
            "set" | "bag" | "sequence" | "ordered-set" => &["type", "elements"],
            "map" => &["type", "entries"],
            "record" => &["type", "name", "fields"],
            "tuple" => &["type", "name", "components"],
            "enum" => &["type", "name", "member"],
            "union" => &["type", "name", "member", "components"],
            "rational" if value.get("unit").is_some() => {
                &["type", "numerator", "denominator", "unit"]
            }
            "rational" => &["type", "numerator", "denominator"],
            "decimal" if value.get("unit").is_some() => &["type", "coefficient", "scale", "unit"],
            "decimal" => &["type", "coefficient", "scale"],
            _ => return Err(scope.fail(ReferenceFailure::MalformedWire)),
        };
        let map = scope.closed(value, fields)?;
        let mut out = json::DeepMap(Map::new());
        for name in fields {
            let input = &map[*name];
            let output = scope.member(name, |s| {
                if kind == "option" && *name == "value" {
                    return if input.is_null() {
                        Ok(Value::Null)
                    } else {
                        children
                            .next()
                            .ok_or_else(|| s.fail(ReferenceFailure::MalformedWire))
                    };
                }
                if matches!(*name, "elements" | "components" | "entries" | "fields") {
                    let array = input
                        .as_array()
                        .ok_or_else(|| s.fail(ReferenceFailure::MalformedWire))?;
                    let mut items = json::DeepArray(s.array(array.len())?);
                    for (index, element) in array.iter().enumerate() {
                        s.reserve(20)?;
                        let index = index.to_string();
                        let converted = s.member(&index, |s| match *name {
                            "entries" | "fields" => {
                                let names: &[&str] = if *name == "entries" {
                                    &["key", "value"]
                                } else {
                                    &["name", "value"]
                                };
                                let row = s.closed(element, names)?;
                                let mut converted = json::DeepMap(Map::new());
                                for child in names {
                                    let item = s.member(child, |s| {
                                        if *child == "name" {
                                            let text = s.string(&row[*child])?;
                                            Ok(Value::String(s.text(text)?))
                                        } else if *name == "fields" && row[*child].is_null() {
                                            Ok(Value::Null)
                                        } else {
                                            children.next().ok_or_else(|| {
                                                s.fail(ReferenceFailure::MalformedWire)
                                            })
                                        }
                                    })?;
                                    s.put(&mut converted, child, item)?;
                                }
                                Ok(Value::Object(std::mem::take(&mut converted.0)))
                            }
                            _ => children
                                .next()
                                .ok_or_else(|| s.fail(ReferenceFailure::MalformedWire)),
                        })?;
                        items.push(converted);
                    }
                    if matches!(kind, "set" | "bag" | "map") {
                        sort_values(&mut items, kind == "map", kind != "bag", s)?;
                    }
                    return Ok(Value::Array(std::mem::take(&mut items.0)));
                }
                if kind == "boolean" && *name == "value" {
                    return input
                        .as_bool()
                        .map(Value::Bool)
                        .ok_or_else(|| s.fail(ReferenceFailure::MalformedWire));
                }
                let text = s.string(input)?;
                s.work(text.len())?;
                if (matches!(
                    *name,
                    "numerator" | "denominator" | "coefficient" | "scale" | "nanoseconds"
                ) || (kind == "integer" && *name == "value"))
                    && (!integer_text(text)
                        || (*name == "denominator" && (text.starts_with('-') || text == "0")))
                {
                    return Err(s.fail(ReferenceFailure::MalformedWire));
                }
                if *name == "bits" {
                    s.work(text.len())?;
                    let width = if kind == "float32" { 8 } else { 16 };
                    if text.len() != width
                        || !text
                            .bytes()
                            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
                    {
                        return Err(s.fail(ReferenceFailure::MalformedWire));
                    }
                }
                Ok(Value::String(s.text(text)?))
            })?;
            scope.put(&mut out, name, output)?;
        }
        Ok(Value::Object(std::mem::take(&mut out.0)))
    }

    /// Bind a catalog to the exact runtime owners that will replay its values.
    ///
    /// # Errors
    /// Refuses a foreign package/model even if its printed identities match.
    #[implements("FR-940-AC-61")]
    pub fn new(
        catalog: &'c ReferenceCatalog<'m>,
        system: &'c ModelSystem<'r>,
    ) -> Result<Self, ReferenceCodecError> {
        let input = system.input();
        let package_matches = match catalog.source() {
            Some(source) => input
                .reference_source_owner()
                .is_some_and(|actual| std::ptr::eq(actual, source)),
            None => input.package_owner().is_some_and(|actual| {
                catalog
                    .package()
                    .is_some_and(|package| std::ptr::eq(actual.package().package(), package))
            }),
        };
        if !package_matches
            || !catalog
                .model()
                .is_some_and(|model| std::ptr::eq(model, system.reference_model()))
        {
            return Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::ForeignCatalog,
                pointer: String::new(),
            });
        }
        Ok(Self {
            catalog,
            runtime: ReferenceRuntime::Model(system),
            observation: None,
        })
    }

    /// Select the admitted observation that will consume restored references.
    /// Model identity authority alone remains sufficient for encoding.
    ///
    /// # Errors
    /// Refuses an observation produced by another runtime or a call codec.
    #[implements("FR-940-AC-62")]
    pub fn with_observation(
        mut self,
        observation: &'c fsl_eval::simulation::model::StateObservation,
    ) -> Result<Self, ReferenceCodecError> {
        let authentic = match &self.runtime {
            ReferenceRuntime::Model(system) => {
                system.observation_environment(observation).is_some()
            }
            ReferenceRuntime::Call(_) => false,
        };
        if !authentic {
            return Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::ForeignObservation,
                pointer: String::new(),
            });
        }
        self.observation = Some(observation);
        Ok(self)
    }

    /// Use the original checked function-call package, model admission and
    /// object environment. No simulator or caller-supplied universe map is
    /// accepted as a substitute for the normalized admission owner.
    ///
    /// # Errors
    /// Refuses a catalog from another package or model-admission operation.
    pub fn for_checked_call(
        catalog: &'c ReferenceCatalog<'m>,
        source: &CheckedPackage,
        models: &SelectedModels,
        objects: &'c ObjectEnvironment,
    ) -> Result<Self, ReferenceCodecError> {
        let matches = catalog
            .source()
            .is_some_and(|actual| std::ptr::eq(actual, source))
            && catalog.package().is_none()
            && catalog
                .selected_models()
                .is_some_and(|actual| std::ptr::eq(actual, models));
        Self::call_context(catalog, objects, matches)
    }

    fn call_context(
        catalog: &'c ReferenceCatalog<'m>,
        objects: &'c ObjectEnvironment,
        matches: bool,
    ) -> Result<Self, ReferenceCodecError> {
        if !matches || catalog.model().is_some() {
            return Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::ForeignCatalog,
                pointer: String::new(),
            });
        }
        Ok(Self {
            catalog,
            runtime: ReferenceRuntime::Call(objects),
            observation: None,
        })
    }

    /// A model route's restored reference must be held by the consuming
    /// observation. A direct call's reference is not checked here: the call's
    /// own admission decides it, in declared parameter order, as
    /// `DanglingReference { position }` or under the environment's
    /// unresolved-reference policy.
    #[implements("FR-940-AC-62")]
    #[implements("FR-100-AC-17")]
    fn restored_membership(
        &self,
        object: &str,
        object_type: &Value,
        universe: &Value,
        scope: &mut Scope<'_, '_>,
    ) -> Result<(), ReferenceCodecError> {
        let objects = match &self.runtime {
            ReferenceRuntime::Model(system) => {
                let observation = self
                    .observation
                    .ok_or_else(|| scope.fail(ReferenceFailure::MissingObservation))?;
                system
                    .observation_environment(observation)
                    .ok_or_else(|| scope.fail(ReferenceFailure::ForeignObservation))?
            }
            ReferenceRuntime::Call(_) => return Ok(()),
        };
        for (member, _) in objects.objects().iter() {
            scope.work(1)?;
            if !scope.equal_text(member.object().as_str(), object)?
                || !scope.effective_matches(object_type, member.object_type())?
            {
                continue;
            }
            let expected = scope
                .with_admission(|admission| admission.node_json(member.universe().root_type()))?;
            if scope.same_json(universe, &expected)? {
                return Ok(());
            }
        }
        Err(scope.fail(ReferenceFailure::UnknownObject))
    }

    fn reference(
        &self,
        value: &Value,
        restore: bool,
        scope: &mut Scope<'_, 'm>,
    ) -> Result<Value, ReferenceCodecError> {
        self.reference_for(
            value,
            if restore {
                ReferencePurpose::Restore
            } else {
                ReferencePurpose::Encode
            },
            scope,
        )
    }

    test_support_public!(pub(crate),
    /// Convert a reference while restoring the original normalization owner.
    fn reference_for(
        &self,
        value: &Value,
        purpose: ReferencePurpose,
        scope: &mut Scope<'_, 'm>,
    ) -> Result<Value, ReferenceCodecError> {
        let owner = scope.normalization_owner;
        let result = self.reference_in(value, purpose, scope);
        scope.normalization_owner = owner;
        result
    }
    );

    #[implements("FSpec-FR-181-AC-21", "FR-741-AC-7", "FR-286-AC-41")]
    fn reference_in(
        &self,
        value: &Value,
        purpose: ReferencePurpose,
        scope: &mut Scope<'_, 'm>,
    ) -> Result<Value, ReferenceCodecError> {
        let (native_output, hex_input, membership) = match purpose {
            ReferencePurpose::Encode => (false, false, false),
            ReferencePurpose::EncodeWire => (false, true, false),
            ReferencePurpose::Restore => (true, true, true),
            ReferencePurpose::InspectBackend => (false, true, false),
        };
        let map = scope.closed(value, &["type", "universe", "object_type", "identity"])?;
        if map["type"].as_str() != Some("reference") {
            return Err(scope.fail(ReferenceFailure::MalformedWire));
        }
        let declaration = scope.member("object_type", |s| {
            if self.catalog.snapshot_models().is_none() {
                s.validate_effective(&map["object_type"])?;
            }
            for declaration in self.catalog.declarations() {
                let previous = s.normalization_owner;
                if let Some(owner) = declaration.normalization_owner() {
                    s.normalization_owner = Some(owner);
                    s.validate_effective(&map["object_type"])?;
                }
                s.work(1)?;
                let matches = s.effective_matches(&map["object_type"], declaration.effective())?;
                if matches {
                    if let Some(owner) = declaration.normalization_owner() {
                        s.normalization_owner = Some(owner);
                    }
                    return Ok(declaration);
                }
                s.normalization_owner = previous;
            }
            Err(s.fail(ReferenceFailure::UnknownDeclaration))
        })?;
        let universe = scope.member("universe", |s| s.node(&map["universe"], 0))?;
        let object = scope.member("identity", |s| {
            let text = s.string(&map["identity"])?;
            if hex_input {
                s.hex_decode(text)
            } else {
                if text.is_empty() {
                    return Err(s.fail(ReferenceFailure::InvalidIdentity));
                }
                s.text(text)
            }
        })?;
        // Native construction validates the universe/type combination;
        // restoration additionally checks the consuming observation below.
        let native = self.native_reference(declaration, &object, scope)?;
        let expected = native.universe().root_type();
        // Shared NodeId codec receives a shape already bounded and charged by
        // `node`; budget the encoded temporary before the owner codec allocates.
        let expected_json = scope.with_admission(|admission| admission.node_json(expected))?;
        if !scope.same_json(&universe, &expected_json)? {
            return scope.member("universe", |s| {
                Err(s.fail(ReferenceFailure::IncompatibleUniverse))
            });
        }
        let object_type = scope.effective_json(declaration.effective())?;
        if membership {
            scope.member("identity", |scope| {
                self.restored_membership(&object, &object_type, &universe, scope)
            })?;
        }
        let identity = if native_output {
            object
        } else {
            scope.member("identity", |s| s.hex_encode(&object))?
        };
        let mut out = Map::new();
        let tag = Value::String(scope.text("reference")?);
        scope.put(&mut out, "type", tag)?;
        scope.put(&mut out, "universe", universe)?;
        scope.put(&mut out, "object_type", object_type)?;
        scope.put(&mut out, "identity", Value::String(identity))?;
        Ok(Value::Object(out))
    }

    /// Convert a closed native typed value to the backend reference contract.
    /// `max_depth` is the caller's existing typed-value nesting ceiling.
    ///
    /// # Errors
    /// Preserves typed shape, identity, universe and runtime resource failures.
    pub fn encode_value(
        &self,
        value: &Value,
        resources: ReferenceResources<'_>,
        max_depth: usize,
    ) -> Result<Value, ReferenceCodecError> {
        self.value(
            value,
            false,
            0,
            &mut Scope {
                bounds: resources.bounds,
                storage: resources.storage,
                held: RefCell::new(None),
                charge: resources.charge,
                work: resources.work,
                normalization_owner: None,
                path: String::new(),
                max_depth,
            },
        )
    }

    /// Admit the borrowed writer's native typed bytes before converting its
    /// references under the original caller budget.
    /// `max_depth` is the caller's limit; `usize::MAX` means no depth limit.
    ///
    /// # Errors
    /// Original typed wire, authority, normalization and caller failures.
    pub fn encode_value_bytes(
        &self,
        written: &[u8],
        resources: ReferenceResources<'_>,
        max_depth: usize,
    ) -> Result<Value, ReferenceCodecError> {
        let mut scope = Scope {
            bounds: resources.bounds,
            storage: resources.storage,
            held: RefCell::new(None),
            charge: resources.charge,
            work: resources.work,
            normalization_owner: None,
            path: String::new(),
            max_depth,
        };
        let text = std::str::from_utf8(written)
            .map_err(|_| scope.fail(ReferenceFailure::MalformedWire))?;
        let value = json::DeepJson(Some(parse_text(text, &mut scope)?));
        self.value(
            value.0.as_ref().expect("admitted native value"),
            false,
            0,
            &mut scope,
        )
    }

    /// Restore a closed backend typed value to its exact native representation.
    ///
    /// # Errors
    /// Preserves typed shape, identity, universe and runtime resource failures.
    pub fn restore_value(
        &self,
        value: &Value,
        resources: ReferenceResources<'_>,
        max_depth: usize,
    ) -> Result<Value, ReferenceCodecError> {
        self.value(
            value,
            true,
            0,
            &mut Scope {
                bounds: resources.bounds,
                storage: resources.storage,
                held: RefCell::new(None),
                charge: resources.charge,
                work: resources.work,
                normalization_owner: None,
                path: String::new(),
                max_depth,
            },
        )
    }

    /// Encode a genuine native reference with the same converter as nested values.
    ///
    /// # Errors
    /// Preserves catalog, universe, identity and caller resource refusals.
    pub fn encode_reference(
        &self,
        reference: &ObjectReference,
        resources: ReferenceResources<'_>,
        max_depth: usize,
    ) -> Result<Value, ReferenceCodecError> {
        let mut scope = Scope {
            bounds: resources.bounds,
            storage: resources.storage,
            held: RefCell::new(None),
            charge: resources.charge,
            work: resources.work,
            normalization_owner: None,
            path: String::new(),
            max_depth,
        };
        if self.catalog.snapshot_models().is_some() {
            scope.normalization_owner = Some(
                self.catalog
                    .normalization_owner_for(reference)
                    .map_err(|cause| ReferenceCodecError::Normalization {
                        cause,
                        pointer: String::new(),
                    })?
                    .ok_or_else(|| scope.fail(ReferenceFailure::UnknownDeclaration))?,
            );
        }
        let native = scope.with_admission(|admission| {
            admission.encoded(filament_canonical::Limits::new(u64::MAX), |writer| {
                fsl_eval::simulation::model::encode_reference(reference, writer)
            })
        })?;
        let text = std::str::from_utf8(&native)
            .map_err(|_| scope.fail(ReferenceFailure::MalformedWire))?;
        let value = parse_text(text, &mut scope)?;
        self.reference(&value, false, &mut scope)
    }

    /// Restore a backend reference using the catalog's actual native model.
    ///
    /// # Errors
    /// Invalid backend octets never become a lossy native ObjectId.
    pub fn restore_reference(
        &self,
        value: &Value,
        resources: ReferenceResources<'_>,
        max_depth: usize,
    ) -> Result<ObjectReference, ReferenceCodecError> {
        let mut scope = Scope {
            bounds: resources.bounds,
            storage: resources.storage,
            held: RefCell::new(None),
            charge: resources.charge,
            work: resources.work,
            normalization_owner: None,
            path: String::new(),
            max_depth,
        };
        let native = self.reference(value, true, &mut scope)?;
        for declaration in self.catalog.declarations() {
            if scope.effective_matches(&native["object_type"], declaration.effective())? {
                let identity = scope.string(&native["identity"])?;
                return self.native_reference(declaration, identity, &mut scope);
            }
        }
        Err(scope.fail(ReferenceFailure::UnknownDeclaration))
    }

    /// Restore receiver/arguments before constructing a native transition.
    /// Operation identity is retained verbatim as its canonical JSON value.
    ///
    /// # Errors
    /// Refuses malformed transitions and preserves caller budget/cancellation.
    pub fn restore_transition(
        &self,
        value: &Value,
        resources: ReferenceResources<'_>,
        max_depth: usize,
        limits: filament_canonical::Limits,
    ) -> Result<ModelTransition, ReferenceCodecError> {
        let mut scope = Scope {
            bounds: resources.bounds,
            storage: resources.storage,
            held: RefCell::new(None),
            charge: resources.charge,
            work: resources.work,
            normalization_owner: None,
            path: String::new(),
            max_depth,
        };
        self.restore_transition_in(value, &mut scope, limits, Arguments::Typed)
    }

    #[implements("FR-120-AC-39", "FSpec-FR-418-AC-23")]
    fn restore_transition_in(
        &self,
        value: &Value,
        scope: &mut Scope<'_, 'm>,
        limits: filament_canonical::Limits,
        form: Arguments,
    ) -> Result<ModelTransition, ReferenceCodecError> {
        // The one transition type checks the shape; the scope charges for the
        // walk and spells the locus.
        let map = scope.closed(value, &TransitionIdentity::MEMBERS)?;
        let members = TransitionIdentity::members(value).map_err(|defect| {
            scope.path.push_str(&defect.pointer);
            scope.fail(ReferenceFailure::MalformedWire)
        })?;
        // FR-120's reader rule: a string holding an identity text is that
        // text and any other string a name. The empty name is none.
        let operation = scope.member("operation", |s| {
            let operation = if WrittenOperation::is_identity_text(members.operation) {
                s.text(members.operation)?
            } else {
                let operation = s.json(&map["operation"], 0)?;
                canonical_text(&operation, s, limits)?
            };
            WrittenOperation::admit_identity_text(operation)
                .ok_or_else(|| s.fail(ReferenceFailure::MalformedWire))
        })?;
        let receiver = scope.member("receiver", |s| {
            let Some(receiver) = members.receiver else {
                return Ok(None);
            };
            let restored = self.value(receiver, true, 0, s)?;
            canonical_text(&restored, s, limits).map(Some)
        })?;
        let arguments = scope.member("arguments", |s| {
            let array = members.arguments;
            let bytes = array
                .len()
                .checked_mul(size_of::<String>())
                .ok_or_else(|| s.stopped(ModelKeyError::SizeOverflow))?;
            s.reserve(bytes)?;
            let mut arguments = Vec::new();
            arguments
                .try_reserve_exact(array.len())
                .map_err(|_| s.allocation(bytes))?;
            for (index, argument) in array.iter().enumerate() {
                s.reserve(20)?;
                let index = index.to_string();
                arguments.push(s.member(&index, |s| {
                    let restored = self.argument(form, argument, true, s)?;
                    canonical_text(&restored, s, limits)
                })?);
            }
            Ok(arguments)
        })?;
        // The model-transition owner checks canonical text through its arena
        // reader. Reserve its validation storage before invoking that owner.
        let mut bytes = operation.len();
        for text in receiver.iter().chain(arguments.iter()) {
            bytes = bytes
                .checked_add(text.len())
                .ok_or_else(|| scope.stopped(ModelKeyError::SizeOverflow))?;
        }
        scope.work(bytes)?;
        let validation_bytes = bytes
            .checked_mul(64)
            .ok_or_else(|| scope.stopped(ModelKeyError::SizeOverflow))?;
        scope.reserve(validation_bytes)?;
        let transition =
            ModelTransition::new(operation, receiver, arguments, limits).map_err(|source| {
                ReferenceCodecError::Transition {
                    source,
                    pointer: std::mem::take(&mut scope.path),
                }
            })?;
        // FR-120-AC-40: a codec over a model owns the package's operations, so
        // a node URI is restored to its declaration identity here. A codec over
        // a call has no operations and reads the name as written.
        let ReferenceRuntime::Model(system) = &self.runtime else {
            return Ok(transition);
        };
        OperationIdentities::from_identity_texts(system.operation_identity_texts())
            .restore(transition)
            .map_err(|_| {
                scope.path.push_str("/operation");
                scope.fail(ReferenceFailure::MalformedWire)
            })
    }

    /// Encode every reference in a native transition without changing it.
    ///
    /// # Errors
    /// Preserves typed conversion and caller resource/cancellation refusals.
    pub fn encode_transition(
        &self,
        transition: &ModelTransition,
        resources: ReferenceResources<'_>,
        max_depth: usize,
    ) -> Result<Value, ReferenceCodecError> {
        let mut scope = Scope {
            bounds: resources.bounds,
            storage: resources.storage,
            held: RefCell::new(None),
            charge: resources.charge,
            work: resources.work,
            normalization_owner: None,
            path: String::new(),
            max_depth,
        };
        self.encode_transition_in(transition, &mut scope, Arguments::Typed)
    }

    #[implements("FR-120-AC-40", "FSpec-FR-418-AC-23")]
    fn encode_transition_in(
        &self,
        transition: &ModelTransition,
        scope: &mut Scope<'_, 'm>,
        form: Arguments,
    ) -> Result<Value, ReferenceCodecError> {
        let identity = scope.member("operation", |s| parse_text(transition.operation(), s))?;
        if !matches!(identity, Value::String(_) | Value::Object(_)) {
            return scope.member(
                "operation",
                |s| Err(s.fail(ReferenceFailure::MalformedWire)),
            );
        }
        // FSpec FR-181 writes the operation as one string.
        let operation = scope.member("operation", |s| {
            s.text(crate::written_operation::WrittenOperation::spelling(
                &identity,
                transition.operation(),
            ))
        })?;
        let receiver = scope.member("receiver", |s| match transition.receiver() {
            None => Ok(Value::Null),
            Some(text) => {
                let native = parse_text(text, s)?;
                self.value(&native, false, 0, s)
            }
        })?;
        let mut arguments = scope.array(transition.arguments().len())?;
        scope.member("arguments", |s| {
            for (index, argument) in transition.arguments().iter().enumerate() {
                s.reserve(20)?;
                let index = index.to_string();
                arguments.push(s.member(&index, |s| {
                    let native = parse_text(argument, s)?;
                    self.argument(form, &native, false, s)
                })?);
            }
            Ok(())
        })?;
        let mut out = Map::new();
        let tag = Value::String(scope.text("transition")?);
        scope.put(&mut out, "type", tag)?;
        scope.put(&mut out, "operation", Value::String(operation))?;
        scope.put(&mut out, "receiver", receiver)?;
        scope.put(&mut out, "arguments", Value::Array(arguments))?;
        Ok(Value::Object(out))
    }

    /// Restore an `over` object using the original request's retained selection.
    /// The producer must pass that original selection, never a reconstructed one.
    /// Conversion alone does not authenticate a trace or its enabled transitions.
    ///
    /// # Errors
    /// Refuses absent/wrong population, missing members and reference failures.
    #[implements("FR-940-AC-62")]
    pub fn restore_over_binding(
        &self,
        value: &Value,
        selected: Option<&ModelInstance>,
        binding: &PopulationBinding,
        resources: ReferenceResources<'_>,
        max_depth: usize,
    ) -> Result<ModelInstance, ReferenceCodecError> {
        let mut scope = Scope {
            bounds: resources.bounds,
            storage: resources.storage,
            held: RefCell::new(None),
            charge: resources.charge,
            work: resources.work,
            normalization_owner: None,
            path: String::new(),
            max_depth,
        };
        let selected = selected.ok_or_else(|| scope.fail(ReferenceFailure::MissingPopulation))?;
        if let ReferenceRuntime::Call(objects) = &self.runtime {
            let mut bindings = objects.population_bindings();
            let mut owned = false;
            loop {
                scope.work(1)?;
                let Some(actual) = bindings.next() else {
                    break;
                };
                if std::ptr::eq(actual, binding) {
                    owned = true;
                    break;
                }
            }
            if !owned {
                return Err(scope.fail(ReferenceFailure::WrongPopulation));
            }
        }
        if !scope.equal_text(
            &selected.population.package,
            &binding.population_key().package,
        )? || !scope.equal_text(&selected.population.node, &binding.population_key().node)?
        {
            return Err(scope.fail(ReferenceFailure::WrongPopulation));
        }
        let native = self.reference(value, true, &mut scope)?;
        let object = native
            .get("identity")
            .and_then(Value::as_str)
            .ok_or_else(|| scope.fail(ReferenceFailure::MalformedWire))?;
        if !scope.equal_text(object, &selected.key)? {
            return Err(scope.fail(ReferenceFailure::WrongPopulation));
        }
        if let ReferenceRuntime::Model(system) = &self.runtime {
            let observation = self
                .observation
                .ok_or_else(|| scope.fail(ReferenceFailure::MissingObservation))?;
            let objects = system
                .observation_environment(observation)
                .ok_or_else(|| scope.fail(ReferenceFailure::ForeignObservation))?;
            let mut populations = system.populations().iter();
            let mut present = false;
            loop {
                scope.work(1)?;
                let Some(population) = populations.next() else {
                    break;
                };
                if !scope.equal_text(&population.key.package, &selected.population.package)?
                    || !scope.equal_text(&population.key.node, &selected.population.node)?
                {
                    continue;
                }
                let population_key = PopulationKey::from_declaration(&population.key);
                for member in objects.population_members(&population_key).unwrap_or(&[]) {
                    scope.work(1)?;
                    if !scope.equal_text(member.object().as_str(), object)?
                        || !scope.effective_matches(&native["object_type"], member.object_type())?
                    {
                        continue;
                    }
                    let universe = scope.with_admission(|admission| {
                        admission.node_json(member.universe().root_type())
                    })?;
                    if scope.same_json(&native["universe"], &universe)? {
                        present = true;
                        break;
                    }
                }
                break;
            }
            if !present {
                return Err(scope.fail(ReferenceFailure::WrongPopulation));
            }
        }
        for member in binding.members().keys() {
            scope.work(1)?;
            if !scope.equal_text(&member.object, object)? {
                continue;
            }
            let matches = scope.effective_matches(&native["object_type"], &member.type_identity)?;
            if !matches {
                continue;
            }
            let expected = binding.universe().root_type();
            let expected = scope.with_admission(|admission| admission.node_json(expected))?;
            if !scope.same_json(&native["universe"], &expected)? {
                return Err(scope.fail(ReferenceFailure::WrongPopulation));
            }
            let key = scope.text(&selected.key)?;
            let package = scope.text(&selected.population.package)?;
            let node = scope.text(&selected.population.node)?;
            return Ok(ModelInstance {
                population: filament_checked::key::DeclarationKey { package, node },
                key,
            });
        }
        Err(scope.fail(ReferenceFailure::WrongPopulation))
    }
}

/// Internal operations on [`ReferenceCodec`] used by higher replay layers.
#[doc(hidden)]
pub trait ReferenceCodecExt<'c, 'm, 'r>: Sized {
    /// Use a strictly admitted function-call package and its actual model
    /// admission with the same shared recursive converter.
    ///
    /// # Errors
    /// Refuses a catalog from another package or model-admission operation.
    fn for_admitted_call(
        catalog: &'c ReferenceCatalog<'m>,
        package: &CheckedPackageV2,
        models: &[fsl_semantics::model::intake::NormalizedModel],
        objects: &'c ObjectEnvironment,
    ) -> Result<Self, ReferenceCodecError>;
}

impl<'c, 'm, 'r> ReferenceCodecExt<'c, 'm, 'r> for ReferenceCodec<'c, 'm, 'r> {
    fn for_admitted_call(
        catalog: &'c ReferenceCatalog<'m>,
        package: &CheckedPackageV2,
        models: &[fsl_semantics::model::intake::NormalizedModel],
        objects: &'c ObjectEnvironment,
    ) -> Result<Self, ReferenceCodecError> {
        let matches = catalog.source().is_none()
            && catalog
                .package()
                .is_some_and(|actual| std::ptr::eq(actual, package))
            && catalog
                .snapshot_models()
                .is_some_and(|actual| std::ptr::eq(actual, models));
        Self::call_context(catalog, objects, matches)
    }
}

#[ix_trace_rs::string_edge]
fn integer_text(text: &str) -> bool {
    let digits = text.strip_prefix('-').unwrap_or(text);
    !digits.is_empty()
        && digits.bytes().all(|b| b.is_ascii_digit())
        && (digits == "0" || !digits.starts_with('0'))
        && text != "-0"
}

/// Read native typed-value bytes using the caller's existing work and
/// physical-reservation policy. Reference authentication remains the codec's.
/// Its legacy parsed-number construction retains the historical unadmitted
/// text parser. Strict bounded materialization uses original writer metadata
/// or an already-owned original result's admitted number clone.
///
/// # Errors
/// The original caller/cancellation refusal or malformed typed JSON.
pub fn admit_native_value_bytes(
    written: &[u8],
    resources: ReferenceResources<'_>,
    max_depth: usize,
) -> Result<Value, ReferenceCodecError> {
    let mut scope = Scope {
        bounds: resources.bounds,
        storage: resources.storage,
        held: RefCell::new(None),
        charge: resources.charge,
        work: resources.work,
        normalization_owner: None,
        path: String::new(),
        max_depth,
    };
    let text =
        std::str::from_utf8(written).map_err(|_| scope.fail(ReferenceFailure::MalformedWire))?;
    parse_text(text, &mut scope)
}

fn parse_text(text: &str, scope: &mut Scope<'_, '_>) -> Result<Value, ReferenceCodecError> {
    match scope.with_admission(|admission| admission.json_value(text.as_bytes())) {
        Err(ReferenceCodecError::Key {
            source: ModelKeyError::Unsupported(json::MALFORMED),
            ..
        }) => Err(scope.fail(ReferenceFailure::MalformedWire)),
        other => other,
    }
}

fn canonical_text(
    value: &Value,
    scope: &mut Scope<'_, '_>,
    limits: filament_canonical::Limits,
) -> Result<String, ReferenceCodecError> {
    let bytes = scope.with_admission(|admission| admission.canonical(value, limits))?;
    String::from_utf8(bytes).map_err(|_| scope.fail(ReferenceFailure::MalformedWire))
}

fn sort_values(
    values: &mut Vec<Value>,
    map: bool,
    unique: bool,
    scope: &mut Scope<'_, '_>,
) -> Result<(), ReferenceCodecError> {
    let capacity = values
        .len()
        .checked_mul(size_of::<(Vec<u8>, Value)>())
        .ok_or_else(|| scope.stopped(ModelKeyError::SizeOverflow))?;
    scope.reserve(capacity)?;
    let mut keyed = Vec::new();
    keyed
        .try_reserve_exact(values.len())
        .map_err(|_| scope.allocation(capacity))?;
    for value in values.drain(..) {
        let key = if map { &value["key"] } else { &value };
        let bytes =
            canonical_text(key, scope, filament_canonical::Limits::new(u64::MAX))?.into_bytes();
        keyed.push((bytes, value));
    }
    // Fallible insertion sort permits charging every compared byte before the
    // comparison; no comparator hides a denied work charge.
    for index in 1..keyed.len() {
        let mut at = index;
        while at > 0 {
            scope.work(
                keyed[at - 1]
                    .0
                    .len()
                    .min(keyed[at].0.len())
                    .saturating_add(1),
            )?;
            match keyed[at - 1].0.cmp(&keyed[at].0) {
                std::cmp::Ordering::Greater => {
                    scope.work(1)?;
                    keyed.swap(at - 1, at);
                    at -= 1;
                }
                std::cmp::Ordering::Equal if unique => {
                    return Err(scope.fail(ReferenceFailure::MalformedWire));
                }
                _ => break,
            }
        }
    }
    values.extend(keyed.into_iter().map(|(_, value)| value));
    Ok(())
}

/// Canonical writer admission shares the caller's bounds and storage owner.
/// Both writer scratch and sink output bytes are reserved on the held lease
/// before the buffer grows; cancellation is polled before each step.
struct Admission<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    held: &'a RefCell<Option<StorageLease>>,
    failure: RefCell<Option<ModelKeyError>>,
    charge: Option<NormalizationReferenceBudget<'a>>,
    work: Option<CallerWork<'a>>,
    normalization_owner: Option<&'a fsl_semantics::model::intake::NormalizedModel>,
    normalization_failure:
        RefCell<Option<fsl_semantics::model::accounting::NormalizationIncomplete>>,
}

/// The marker a refused normalization charge leaves in the codec's error
/// slot; the retained [`NormalizationIncomplete`] is what is reported.
///
/// [`NormalizationIncomplete`]: fsl_semantics::model::accounting::NormalizationIncomplete
const NORMALIZATION_STOPPED: &str = "reference normalization stopped";

/// The marker a refused caller work hook leaves in the codec's error slot;
/// the caller holds the stop its own run recorded and reports that instead.
const CALLER_WORK_REFUSED: &str = "caller work refused";

/// Reserve `bytes` more on `held`, creating the lease on `storage` first.
fn hold(
    held: &RefCell<Option<StorageLease>>,
    storage: &StorageBudget,
    bytes: usize,
) -> Result<(), Stop> {
    let capacity = || {
        Stop::Physical(filament_exact::PhysicalStop::Capacity {
            requested: filament_exact::Needed::Unrepresentable,
        })
    };
    let bytes = u64::try_from(bytes).map_err(|_| capacity())?;
    let mut held = held.borrow_mut();
    match held.as_mut() {
        Some(lease) => {
            let total = lease.bytes().checked_add(bytes).ok_or_else(capacity)?;
            lease.resize(total)
        }
        None => {
            *held = Some(storage.reserve(bytes)?);
            Ok(())
        }
    }
}

impl<'a> Admission<'a> {
    fn new(
        bounds: &'a Bounds,
        storage: &'a StorageBudget,
        held: &'a RefCell<Option<StorageLease>>,
        normalization_owner: Option<&'a fsl_semantics::model::intake::NormalizedModel>,
        charge: Option<NormalizationReferenceBudget<'a>>,
    ) -> Self {
        Self {
            bounds,
            storage,
            held,
            charge,
            work: None,
            failure: RefCell::new(None),
            normalization_owner,
            normalization_failure: RefCell::new(None),
        }
    }

    fn with_work(mut self, work: Option<CallerWork<'a>>) -> Self {
        self.work = work;
        self
    }

    fn poll(&self) -> Result<(), ModelKeyError> {
        self.bounds.poll().map_err(ModelKeyError::Stopped)
    }

    fn work(&self, units: usize) -> Result<(), ModelKeyError> {
        self.poll()?;
        let units = u64::try_from(units).map_err(|_| ModelKeyError::SizeOverflow)?;
        if let Some(owner) = self.normalization_owner {
            owner
                .charge_reference_work(
                    fsl_semantics::model::accounting::NormalizationChargePoint::ReferenceResult,
                    units,
                )
                .map_err(|cause| {
                    if self.normalization_failure.borrow().is_none() {
                        *self.normalization_failure.borrow_mut() = Some(cause);
                    }
                    ModelKeyError::Unsupported(NORMALIZATION_STOPPED)
                })?;
        }
        if let Some(charge) = self.charge {
            charge.charge(units).map_err(|cause| {
                if self.normalization_failure.borrow().is_none() {
                    *self.normalization_failure.borrow_mut() = Some(cause);
                }
                ModelKeyError::Unsupported(NORMALIZATION_STOPPED)
            })?;
        }
        if let Some(work) = self.work {
            if !work(units) {
                return Err(ModelKeyError::Unsupported(CALLER_WORK_REFUSED));
            }
        }
        self.poll()
    }

    fn reserve(&self, bytes: usize) -> Result<(), ModelKeyError> {
        self.poll()?;
        hold(self.held, self.storage, bytes)?;
        Ok(())
    }

    fn denied(&self, error: ModelKeyError) -> filament_canonical::Error {
        if self.failure.borrow().is_none() {
            *self.failure.borrow_mut() = Some(error);
        }
        filament_canonical::Error::ReservationDenied { requested: 0 }
    }

    fn encoded(
        &self,
        limits: filament_canonical::Limits,
        encode: impl FnOnce(
            &mut filament_canonical::Writer<'_, Output<'_, '_>>,
        ) -> Result<(), filament_canonical::Error>,
    ) -> Result<Vec<u8>, ModelKeyError> {
        self.poll()?;
        let mut output = Output {
            admission: self,
            bytes: Vec::new(),
        };
        let mut provision = Provision(self);
        let mut writer =
            filament_canonical::Writer::with_reservation(&mut output, limits, &mut provision);
        let result = encode(&mut writer).and_then(|()| writer.finish().map(|_| ()));
        if let Some(error) = self.failure.borrow_mut().take() {
            return Err(error);
        }
        result.map_err(|error| {
            ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::of(
                &error,
                filament_semantic_value::identity_limits::IdentityLimits {
                    input_bytes: limits.max_bytes(),
                },
            ))
        })?;
        self.poll()?;
        Ok(output.bytes)
    }

    fn canonical(
        &self,
        value: &Value,
        limits: filament_canonical::Limits,
    ) -> Result<Vec<u8>, ModelKeyError> {
        use filament_canonical::Encode;
        self.encoded(limits, |writer| value.encode_into(writer))
    }

    fn node_json(&self, node: &filament_exact::NodeKey) -> Result<Value, ModelKeyError> {
        let bytes = self.encoded(filament_canonical::Limits::new(u64::MAX), |writer| {
            fsl_foundation::node_wire::encode_node_key(node, writer)
        })?;
        self.written_json_value(&bytes)
    }

    fn finish<T>(self, result: Result<T, ModelKeyError>) -> Result<T, ModelKeyError> {
        if let Some(error) = self.failure.into_inner() {
            return Err(error);
        }
        result
    }
}

struct Provision<'s, 'a>(&'s Admission<'a>);

impl filament_canonical::Reservation for Provision<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        self.0.reserve(bytes).map_err(|error| {
            self.0.denied(error);
            filament_canonical::ReservationDenied
        })
    }
}

struct Output<'s, 'a> {
    admission: &'s Admission<'a>,
    bytes: Vec<u8>,
}
impl filament_canonical::Sink for Output<'_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        self.admission
            .work(bytes.len())
            .map_err(|e| self.admission.denied(e))?;
        let needed = self
            .bytes
            .len()
            .checked_add(bytes.len())
            .ok_or_else(|| self.admission.denied(ModelKeyError::SizeOverflow))?;
        if needed > self.bytes.capacity() {
            let capacity = self
                .bytes
                .capacity()
                .checked_mul(2)
                .unwrap_or(needed)
                .max(needed);
            self.admission
                .reserve(capacity)
                .map_err(|e| self.admission.denied(e))?;
            self.bytes
                .try_reserve_exact(capacity - self.bytes.len())
                .map_err(|_| {
                    self.admission.denied(ModelKeyError::Encoding(
                        fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                            requested: capacity,
                        },
                    ))
                })?;
        }
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

#[cfg(any(test, feature = "test-support"))]
/// Shared finite scalar budget fixtures and their unit controls.
pub mod tests {
    use filament_exact::{Integer, IntegerDecimalBudget, Meter, Reservation, ReservationDenied};
    use fsl_eval::simulation::model::{ModelKeyBudget, ModelRestoreBudget};

    /// The fixture's original meter and cumulative storage/work counters.
    pub struct Budget {
        /// Scalar arithmetic meter used by the conversion.
        pub meter: Meter,
        /// Storage still available to reserve.
        pub storage_left: usize,
        /// Work still available to admit.
        pub work_left: u64,
        /// Storage admitted so far, without refunds.
        pub storage_used: usize,
    }

    impl Budget {
        /// Start the fixture with these storage and work allowances.
        pub fn new(storage_left: usize, work_left: u64) -> Self {
            Self {
                meter: Meter::new(crate::limits::spine_limits::default_accounting(work_left)),
                storage_left,
                work_left,
                storage_used: 0,
            }
        }
    }

    impl Reservation for Budget {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            let remaining = self
                .storage_left
                .checked_sub(bytes)
                .ok_or(ReservationDenied)?;
            self.storage_used = self
                .storage_used
                .checked_add(bytes)
                .ok_or(ReservationDenied)?;
            self.storage_left = remaining;
            Ok(())
        }
    }

    impl IntegerDecimalBudget for Budget {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.work_left = self.work_left.checked_sub(units).ok_or(ReservationDenied)?;
            Ok(())
        }
    }

    impl ModelKeyBudget for Budget {
        fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
            self.meter
                .charge(
                    filament_exact::Charge::new(filament_exact::ChargePoint::GraphResultRetain)
                        .size(
                            filament_exact::LimitKind::IntegerBits,
                            value.magnitude_bits(),
                        ),
                )
                .map_err(|_| ReservationDenied)
        }
    }

    impl ModelRestoreBudget for Budget {
        fn meter(&mut self) -> &mut Meter {
            &mut self.meter
        }
    }
}

/// Materialize only bytes from the original sealed native/plain integer writer.
/// The existing reader supplies parsed numeric metadata; no text-number parser
/// runs on this strict route. Arbitrary input uses the legacy reader or original
/// owned-value clone boundary, never this trusted-written mode.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub fn written_native_json_with_budget(
    bytes: &[u8],
    resources: ReferenceResources<'_>,
) -> Result<Value, ModelKeyError> {
    let held = RefCell::new(None);
    let admission = Admission::new(
        resources.bounds,
        resources.storage,
        &held,
        None,
        resources.charge,
    )
    .with_work(resources.work);
    let result = admission.written_json_value(bytes);
    admission.finish(result)
}

#[doc(hidden)]
pub use json::RecordingJsonBuildError;

/// Copy the original JSON result through the admitted representation walker.
#[implements("FR-895-AC-57", "FR-895-AC-58")]
pub fn clone_recording_json_with_budget(
    value: &Value,
    resources: ReferenceResources<'_>,
) -> Result<Value, ModelKeyError> {
    let held = RefCell::new(None);
    let admission = Admission::new(
        resources.bounds,
        resources.storage,
        &held,
        None,
        resources.charge,
    )
    .with_work(resources.work);
    let result = admission.borrowed_json(value, usize::MAX);
    admission.finish(result)
}

/// Materialize one already-admitted canonical document with privately held
/// original number ownership hints. Hints confer no result/native authority.
#[implements("FR-895-AC-57", "FR-895-AC-58")]
#[doc(hidden)]
pub fn materialize_recording_document_with_budget(
    document: &filament_canonical::Document,
    original: &Value,
    resources: ReferenceResources<'_>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
) -> Result<Value, RecordingJsonBuildError> {
    let held = RefCell::new(None);
    let admission = Admission::new(
        resources.bounds,
        resources.storage,
        &held,
        None,
        resources.charge,
    )
    .with_work(resources.work);
    let result = admission.recording_json_document(document, original, identity);
    if let Some(error) = admission.failure.into_inner() {
        return Err(RecordingJsonBuildError::Key(error));
    }
    result
}

/// Use the original ordinary scalar owner only at privately selected ordinary
/// item positions. Canonical admission and the common JSON walker remain shared;
/// the selector grants neither native provenance nor new serde reservation hooks.
#[implements("FR-621-AC-33", "FR-621-AC-35")]
#[doc(hidden)]
pub fn materialize_recording_document_with_ordinary_items(
    document: &filament_canonical::Document,
    original: &Value,
    resources: ReferenceResources<'_>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    ordinary_item: &dyn Fn(usize) -> bool,
) -> Result<Value, RecordingJsonBuildError> {
    let held = RefCell::new(None);
    let admission = Admission::new(
        resources.bounds,
        resources.storage,
        &held,
        None,
        resources.charge,
    )
    .with_work(resources.work);
    let result = admission.recording_json_document_with_ordinary_items(
        document,
        original,
        identity,
        ordinary_item,
    );
    if let Some(error) = admission.failure.into_inner() {
        return Err(RecordingJsonBuildError::Key(error));
    }
    result
}

#[cfg(feature = "test-support")]
impl<'c, 'm, 'r> ReferenceCodec<'c, 'm, 'r> {
    /// The runtime used by a codec under test.
    pub fn fixture_runtime(&self) -> &ReferenceRuntime<'c, 'r> {
        &self.runtime
    }

    /// The original catalog for a second observation of the same model.
    pub fn fixture_catalog(&self) -> &'c ReferenceCatalog<'m> {
        self.catalog
    }
}

#[cfg(feature = "test-support")]
impl<'s, 'c, 'm, 'r> ReferenceScope<'s, 'c, 'm, 'r> {
    /// The resource scope shared by the conversion and its test oracle.
    pub fn fixture_scope(&mut self) -> &mut Scope<'s, 'm> {
        &mut self.scope
    }
}

#[cfg(test)]
mod identity_tests {
    use super::tests::Budget;
    use super::{ReferenceCodecError, ReferenceFailure, Scope};
    use filament_exact::Cancel;
    use fsl_eval::simulation::model::ModelKeyError;

    /// Trace: FSpec-FR-181
    #[test]
    fn reference_identity_preserves_unicode_and_hex_looking_text() {
        let mut budget = Budget::new(4096, 4096);
        let cancel = Cancel::new();
        let mut scope = Scope {
            budget: &mut budget,
            cancel: &cancel,
            normalization_owner: None,
            path: String::new(),
            max_depth: 64,
        };
        assert_eq!(scope.hex_encode("雪🙂ab").unwrap(), "e99baaf09f99826162");
        assert_eq!(scope.hex_decode("e99baaf09f99826162").unwrap(), "雪🙂ab");
        assert_eq!(scope.hex_encode("ab").unwrap(), "6162");
        assert_eq!(scope.hex_decode("6162").unwrap(), "ab");
    }

    /// Trace: FSpec-FR-181
    #[test]
    fn reference_identity_refuses_noncanonical_hex_and_non_utf8_octets() {
        for malformed in ["", "0", "0A", "gg", "ff", "c080", "eda080"] {
            let mut budget = Budget::new(4096, 4096);
            let cancel = Cancel::new();
            let mut scope = Scope {
                budget: &mut budget,
                cancel: &cancel,
                normalization_owner: None,
                path: "/identity".to_owned(),
                max_depth: 64,
            };
            assert!(
                matches!(scope.hex_decode(malformed), Err(ReferenceCodecError::Refused { reason: ReferenceFailure::InvalidIdentity, pointer }) if pointer == "/identity"),
                "{malformed}"
            );
        }
    }

    /// Trace: FSpec-FR-181
    #[test]
    fn reference_identity_denies_storage_and_work_before_output_allocation() {
        for (storage, work) in [(0, 4096), (4096, 0)] {
            let mut budget = Budget::new(storage, work);
            let cancel = Cancel::new();
            let mut scope = Scope {
                budget: &mut budget,
                cancel: &cancel,
                normalization_owner: None,
                path: "/identity".to_owned(),
                max_depth: 64,
            };
            assert!(
                matches!(scope.hex_encode("雪"), Err(ReferenceCodecError::Key { source: ModelKeyError::Denied, pointer }) if pointer == "/identity")
            );
            assert_eq!(budget.storage_used, 0);
        }
    }

    /// Trace: FSpec-FR-181
    #[test]
    fn reference_closed_wire_charges_member_text_before_comparing_it() {
        let mut map = serde_json::Map::new();
        map.insert("x".repeat(1024), serde_json::Value::Null);
        let value = serde_json::Value::Object(map);
        let mut budget = Budget::new(0, 1);
        let cancel = Cancel::new();
        let mut scope = Scope {
            budget: &mut budget,
            cancel: &cancel,
            normalization_owner: None,
            path: "/argument".to_owned(),
            max_depth: 64,
        };
        assert!(
            matches!(scope.closed(&value, &["type"]), Err(ReferenceCodecError::Key { source: ModelKeyError::Denied, pointer }) if pointer == "/argument")
        );
        assert_eq!(budget.work_left, 0);
        assert_eq!(budget.storage_used, 0);
    }
}
