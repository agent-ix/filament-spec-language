// SPDX-License-Identifier: AGPL-3.0-or-later
//! The package-bound boundary between native and backend reference identities.

use crate::shared_wire::{identity_digits, identity_octets, TransitionIdentity};
use crate::written_operation::{OperationIdentities, WrittenOperation};
use filament_exact::{
    Cancel, EffectiveId, IdentityCopyError, Integer, IntegerDecimalBudget, ObjectId,
    ObjectReference,
};
use filament_semantic_value::model_transition::{InvalidModelTransition, ModelTransition};
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{ModelKeyError, ModelSystem};
use fsl_package::{CheckedPackage, CheckedPackageV2, ReferenceCatalog, ReferenceDeclaration};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::population::PopulationBinding;
use fsl_semantics::model::{intake::SelectedModels, key::PopulationKey};
use ix_trace_rs::implements;
use serde_json::{Map, Value};
use std::cell::RefCell;
mod json;
mod output;
pub(crate) mod refusal;
pub use output::{
    with_model_output_context, ReferenceOutput, ReferenceOutputError, ReferenceOutputKind,
    TaskProductReferenceError, ZoneCertificateReferenceError, ZoneCertificateWireError,
};
mod values;

#[cfg(test)]
mod resource_tests;

#[cfg(test)]
#[path = "../../examples/config-version/spine_unit.rs"]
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
    /// A complete native identity copy stopped under the actual caller budget.
    #[error("reference identity copy stopped at {pointer}: {cause:?}")]
    IdentityCopy {
        /// Original typed copy/caller cause, without display-text branching.
        cause: IdentityCopyError<ModelKeyError>,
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
    catalog: &'c ReferenceCatalog<'m>,
    runtime: ReferenceRuntime<'c, 'r>,
    observation: Option<&'c fsl_eval::simulation::model::StateObservation>,
}

/// One carrier conversion borrowing the authentic codec and caller's resources.
/// Nested carrier writers share this budget rather than creating fresh limits.
pub struct ReferenceScope<'s, 'c, 'm, 'r> {
    codec: &'s ReferenceCodec<'c, 'm, 'r>,
    scope: Scope<'s, 'm>,
    limits: filament_canonical::Limits,
    carrier_depth: usize,
}

impl ReferenceScope<'_, '_, '_, '_> {
    pub(crate) fn resource_work(&mut self, units: usize) -> Result<(), ReferenceCodecError> {
        self.scope.work(units)
    }

    pub(crate) fn resource_poll(&mut self) -> Result<(), ReferenceCodecError> {
        self.scope.poll()
    }

    pub(crate) fn resource_reserve(&mut self, bytes: usize) -> Result<(), ReferenceCodecError> {
        self.scope.reserve(bytes)
    }

    pub(crate) fn resource_text(&mut self, text: &str) -> Result<String, ReferenceCodecError> {
        self.scope.text(text)
    }

    pub(crate) fn resource_put(
        &mut self,
        map: &mut Map<String, Value>,
        name: &str,
        value: Value,
    ) -> Result<(), ReferenceCodecError> {
        self.scope.put(map, name, value)
    }

    pub(crate) fn resource_json(&mut self, value: &Value) -> Result<Value, ReferenceCodecError> {
        self.scope.json(value, 0)
    }

    pub(crate) fn resource_vec<T>(&mut self, len: usize) -> Result<Vec<T>, ReferenceCodecError> {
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

    pub(crate) fn resource_overflow(&mut self) -> ReferenceCodecError {
        self.scope.stopped(ModelKeyError::SizeOverflow)
    }

    pub(crate) fn resource_allocation(&mut self, bytes: usize) -> ReferenceCodecError {
        self.scope.allocation(bytes)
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

    pub(crate) fn resource_member<T, E: From<ReferenceCodecError>>(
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

    pub(crate) fn resource_suffix<T, E: From<ReferenceCodecError>>(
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

    pub(crate) fn resource_integer(
        &mut self,
        text: &str,
    ) -> Result<Option<Integer>, ReferenceCodecError> {
        self.scope.with_admission(|admission| {
            // The owner's decimal parse touches at most ceil(10n/3)/32
            // 32-bit limbs per digit, including its canonicality scan.
            let limbs = text
                .len()
                .checked_mul(10)
                .map(|bits| bits.div_ceil(3).div_ceil(32).max(1))
                .ok_or(ModelKeyError::SizeOverflow)?;
            admission.work(
                text.len()
                    .checked_mul(limbs)
                    .ok_or(ModelKeyError::SizeOverflow)?,
            )?;
            let result = Integer::parse_reserved(text, &mut IntegerProvision(admission));
            admission.poll()?;
            match result {
                Ok(integer) => Ok(Some(integer)),
                Err(filament_exact::IntegerParseError::NonCanonical(_)) => Ok(None),
                Err(filament_exact::IntegerParseError::Reserve(error)) => {
                    Err(integer_reserve_error(error))
                }
            }
        })
    }

    pub(crate) fn resource_decimal(
        &mut self,
        value: &Integer,
    ) -> Result<String, ReferenceCodecError> {
        self.scope.with_admission(|admission| {
            let result = value
                .try_to_decimal_string_with_budget(usize::MAX, &mut IntegerProvision(admission));
            admission.poll()?;
            result.map_err(|error| match error {
                filament_exact::IntegerDecimalBudgetError::Denied => ModelKeyError::Denied,
                filament_exact::IntegerDecimalBudgetError::Decimal(
                    filament_exact::IntegerDecimalError::Allocation { requested },
                ) => ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::Allocation {
                    requested,
                }),
                filament_exact::IntegerDecimalBudgetError::Decimal(_) => {
                    ModelKeyError::SizeOverflow
                }
            })
        })
    }

    pub(crate) fn resource_clock_name(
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

    pub(crate) fn resource_coprime(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Result<bool, ReferenceCodecError> {
        self.scope.with_admission(|admission| {
            // Binary GCD has at most S halvings and S+1 comparisons for
            // S operand bits; each visits at most the larger limb count.
            let bits = left
                .magnitude_bits()
                .checked_add(right.magnitude_bits())
                .and_then(|n| n.checked_mul(2))
                .and_then(|n| n.checked_add(1))
                .ok_or(ModelKeyError::SizeOverflow)?;
            let limbs = left
                .magnitude_bits()
                .max(right.magnitude_bits())
                .div_ceil(32)
                .max(1);
            let work = bits.checked_mul(limbs).ok_or(ModelKeyError::SizeOverflow)?;
            admission.work(usize::try_from(work).map_err(|_| ModelKeyError::SizeOverflow)?)?;
            let result = left.gcd_reserved(right, &mut IntegerProvision(admission));
            admission.poll()?;
            Ok(result.map_err(integer_reserve_error)? == Integer::one())
        })
    }

    pub(crate) fn resource_add(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Result<Integer, ReferenceCodecError> {
        self.scope.with_admission(|admission| {
            let limbs = left
                .magnitude_bits()
                .max(right.magnitude_bits())
                .div_ceil(32)
                .max(1);
            admission.work(
                usize::try_from(limbs.checked_mul(4).ok_or(ModelKeyError::SizeOverflow)?)
                    .map_err(|_| ModelKeyError::SizeOverflow)?,
            )?;
            let result = left.add_reserved(right, &mut IntegerProvision(admission));
            admission.poll()?;
            result.map_err(integer_reserve_error)
        })
    }

    pub(crate) fn resource_half(&mut self, even: &Integer) -> Result<Integer, ReferenceCodecError> {
        self.scope.with_admission(|admission| {
            let limbs = even.magnitude_bits().div_ceil(32).max(1);
            admission.work(
                usize::try_from(limbs.checked_mul(4).ok_or(ModelKeyError::SizeOverflow)?)
                    .map_err(|_| ModelKeyError::SizeOverflow)?,
            )?;
            let two = Integer::from(2_i64);
            let by = filament_exact::NonZeroInteger::try_from(&two).expect("two is nonzero");
            let result = even.exact_div_reserved(by, &mut IntegerProvision(admission));
            admission.poll()?;
            result.map_err(integer_reserve_error)
        })
    }

    pub(crate) fn resource_compare(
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

    pub(crate) fn resource_rational_unavailable(&mut self) -> ReferenceCodecError {
        ReferenceCodecError::HelperUnavailable {
            helper: ReferenceHelper::RationalConstruction,
            tracking: "QSL-3916",
            pointer: std::mem::take(&mut self.scope.path),
        }
    }

    /// Finish only the outer carrier through the caller's canonical writer.
    /// Nested builders retain the original work/storage budget without emitting
    /// a second root. Reusing the scope starts another independent byte check.
    #[implements("FR-277-AC-14")]
    pub(crate) fn carrier<E: From<ReferenceCodecError>>(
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

    /// Encode both source-transition arms of a task template with one catalog.
    /// State keys and native template identities are never changed.
    ///
    /// # Errors
    /// Retains reference failures, resource denial and cancellation.
    #[implements("FR-277-AC-14")]
    pub fn encode_task_template(
        &mut self,
        template: &crate::TaskTransitionTemplate,
    ) -> Result<Value, ReferenceCodecError> {
        self.carrier(|references| references.encode_task_template_in(template))
    }

    #[implements("FR-277-AC-14")]
    fn encode_task_template_in(
        &mut self,
        template: &crate::TaskTransitionTemplate,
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

    fn task_transition_at(
        &mut self,
        name: &str,
        transition: &ModelTransition,
    ) -> Result<Value, ReferenceCodecError> {
        self.scope.member(name, |scope| {
            self.codec.encode_transition_in(transition, scope)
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
    ) -> Result<crate::TaskTransitionTemplate, ReferenceCodecError> {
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
        Ok(crate::TaskTransitionTemplate {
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

    fn restore_task_at(
        &mut self,
        name: &str,
        value: &Value,
    ) -> Result<ModelTransition, ReferenceCodecError> {
        self.scope.member(name, |scope| {
            scope.member("operation", |s| s.string(&value["operation"]).map(drop))?;
            self.codec.restore_transition_in(value, scope, self.limits)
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
                .encode_transition_in(value, &mut references.scope)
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
            .restore_transition_in(value, &mut self.scope, self.limits)
    }

    /// Restore a task-source arm; its operation must be a string.
    ///
    /// # Errors
    /// Refuses other operation arms and retains all reference refusals.
    pub fn restore_task_transition(
        &mut self,
        value: &Value,
    ) -> Result<ModelTransition, ReferenceCodecError> {
        self.scope
            .member("operation", |s| s.string(&value["operation"]).map(drop))?;
        self.restore_transition(value)
    }
}

enum ReferenceRuntime<'c, 'r> {
    Model(&'c ModelSystem<'r>),
    Call(&'c ObjectEnvironment),
}

#[derive(Clone, Copy)]
enum ReferencePurpose {
    Encode,
    EncodeWire,
    Restore,
    InspectBackend,
}

struct Scope<'a, 'n> {
    budget: &'a mut dyn IntegerDecimalBudget,
    cancel: &'a Cancel,
    path: String,
    max_depth: usize,
    normalization_owner: Option<&'n fsl_semantics::model::intake::NormalizedModel>,
}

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
            fsl_eval::simulation::EncodingRefusal::Allocation { requested },
        ))
    }

    fn poll(&mut self) -> Result<(), ReferenceCodecError> {
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(self.stopped(ModelKeyError::Cancelled(cause)));
        }
        Ok(())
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
        } else {
            self.budget
                .work(units)
                .map_err(|_| self.stopped(ModelKeyError::Denied))?;
        }
        self.poll()
    }

    fn with_admission<T>(
        &mut self,
        action: impl FnOnce(&Admission<'_>) -> Result<T, ModelKeyError>,
    ) -> Result<T, ReferenceCodecError> {
        let admission = Admission::new(&mut *self.budget, self.cancel, self.normalization_owner);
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
        self.cancel.poll();
        if let Some(cause) = self.cancel.tripped() {
            return Err(ModelKeyError::Cancelled(cause));
        }
        self.budget
            .reserve(bytes)
            .map_err(|_| ModelKeyError::Denied)?;
        self.cancel.poll();
        match self.cancel.tripped() {
            Some(cause) => Err(ModelKeyError::Cancelled(cause)),
            None => Ok(()),
        }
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
        budget: &'s mut dyn IntegerDecimalBudget,
        cancel: &'s Cancel,
        max_depth: usize,
        limits: filament_canonical::Limits,
    ) -> ReferenceScope<'s, 'c, 'm, 'r> {
        ReferenceScope {
            codec: self,
            scope: Scope {
                budget,
                cancel,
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
                .object_reference(declaration.key(), object)
                .map_err(|cause| ReferenceCodecError::Native {
                cause,
                pointer: std::mem::take(&mut scope.path),
            })?,
            ReferenceRuntime::Call(_) => {
                let effective = declaration
                    .effective()
                    .try_clone_with(&mut |bytes| scope.reserve_key(bytes))
                    .map_err(|cause| ReferenceCodecError::IdentityCopy {
                        cause,
                        pointer: std::mem::take(&mut scope.path),
                    })?;
                let universe = declaration.universe().identity().map_err(|cause| {
                    ReferenceCodecError::Universe {
                        cause,
                        pointer: std::mem::take(&mut scope.path),
                    }
                })?;
                let object = ObjectId::new(scope.text(object)?)
                    .map_err(|_| scope.fail(ReferenceFailure::InvalidIdentity))?;
                ObjectReference::new(universe, effective, object)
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

    /// Use a strictly admitted function-call package and its actual model
    /// admission with the same shared recursive converter.
    ///
    /// # Errors
    /// Refuses a catalog from another package or model-admission operation.
    pub(crate) fn for_admitted_call(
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
        budget: &mut dyn IntegerDecimalBudget,
        cancel: &Cancel,
        max_depth: usize,
    ) -> Result<Value, ReferenceCodecError> {
        self.value(
            value,
            false,
            0,
            &mut Scope {
                budget,
                cancel,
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
        budget: &mut dyn IntegerDecimalBudget,
        cancel: &Cancel,
        max_depth: usize,
    ) -> Result<Value, ReferenceCodecError> {
        let mut scope = Scope {
            budget,
            cancel,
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
        budget: &mut dyn IntegerDecimalBudget,
        cancel: &Cancel,
        max_depth: usize,
    ) -> Result<Value, ReferenceCodecError> {
        self.value(
            value,
            true,
            0,
            &mut Scope {
                budget,
                cancel,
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
        budget: &mut dyn IntegerDecimalBudget,
        cancel: &Cancel,
        max_depth: usize,
    ) -> Result<Value, ReferenceCodecError> {
        let mut scope = Scope {
            budget,
            cancel,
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
        budget: &mut dyn IntegerDecimalBudget,
        cancel: &Cancel,
        max_depth: usize,
    ) -> Result<ObjectReference, ReferenceCodecError> {
        let mut scope = Scope {
            budget,
            cancel,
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
        budget: &mut dyn IntegerDecimalBudget,
        cancel: &Cancel,
        max_depth: usize,
        limits: filament_canonical::Limits,
    ) -> Result<ModelTransition, ReferenceCodecError> {
        let mut scope = Scope {
            budget,
            cancel,
            normalization_owner: None,
            path: String::new(),
            max_depth,
        };
        self.restore_transition_in(value, &mut scope, limits)
    }

    #[implements("FR-120-AC-39")]
    fn restore_transition_in(
        &self,
        value: &Value,
        scope: &mut Scope<'_, 'm>,
        limits: filament_canonical::Limits,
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
                    let restored = self.value(argument, true, 0, s)?;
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
        budget: &mut dyn IntegerDecimalBudget,
        cancel: &Cancel,
        max_depth: usize,
    ) -> Result<Value, ReferenceCodecError> {
        let mut scope = Scope {
            budget,
            cancel,
            normalization_owner: None,
            path: String::new(),
            max_depth,
        };
        self.encode_transition_in(transition, &mut scope)
    }

    #[implements("FR-120-AC-40")]
    fn encode_transition_in(
        &self,
        transition: &ModelTransition,
        scope: &mut Scope<'_, 'm>,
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
                    self.value(&native, false, 0, s)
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
        budget: &mut dyn IntegerDecimalBudget,
        cancel: &Cancel,
        max_depth: usize,
    ) -> Result<ModelInstance, ReferenceCodecError> {
        let mut scope = Scope {
            budget,
            cancel,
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
    budget: &mut dyn IntegerDecimalBudget,
    cancel: &Cancel,
    max_depth: usize,
) -> Result<Value, ReferenceCodecError> {
    let mut scope = Scope {
        budget,
        cancel,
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

/// Canonical writer admission shares the caller's budget and cancellation. Both
/// writer scratch and sink output allocations are charged before reservation.
struct Admission<'a> {
    budget: RefCell<&'a mut dyn IntegerDecimalBudget>,
    cancel: &'a Cancel,
    failure: RefCell<Option<ModelKeyError>>,
    normalization_owner: Option<&'a fsl_semantics::model::intake::NormalizedModel>,
    normalization_failure:
        RefCell<Option<fsl_semantics::model::accounting::NormalizationIncomplete>>,
}

impl<'a> Admission<'a> {
    fn new(
        budget: &'a mut dyn IntegerDecimalBudget,
        cancel: &'a Cancel,
        normalization_owner: Option<&'a fsl_semantics::model::intake::NormalizedModel>,
    ) -> Self {
        Self {
            budget: RefCell::new(budget),
            cancel,
            failure: RefCell::new(None),
            normalization_owner,
            normalization_failure: RefCell::new(None),
        }
    }

    fn poll(&self) -> Result<(), ModelKeyError> {
        self.cancel.poll();
        match self.cancel.tripped() {
            Some(cause) => Err(ModelKeyError::Cancelled(cause)),
            None => Ok(()),
        }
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
                    ModelKeyError::Denied
                })?;
        } else {
            self.budget
                .borrow_mut()
                .work(units)
                .map_err(|_| ModelKeyError::Denied)?;
        }
        self.poll()
    }

    fn reserve(&self, bytes: usize) -> Result<(), ModelKeyError> {
        self.poll()?;
        self.budget
            .borrow_mut()
            .reserve(bytes)
            .map_err(|_| ModelKeyError::Denied)?;
        self.poll()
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
        result.map_err(|error| match error {
            filament_canonical::Error::ReservationDenied { .. } => ModelKeyError::Denied,
            error => ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::of(
                &error,
                filament_semantic_value::identity_limits::IdentityLimits {
                    input_bytes: limits.max_bytes(),
                },
            )),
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

fn integer_reserve_error(error: filament_exact::IntegerReserveError) -> ModelKeyError {
    match error {
        filament_exact::IntegerReserveError::Denied => ModelKeyError::Denied,
        filament_exact::IntegerReserveError::Allocation { requested } => {
            ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::Allocation { requested })
        }
    }
}

struct IntegerProvision<'s, 'a>(&'s Admission<'a>);

impl filament_exact::Reservation for IntegerProvision<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.0.reserve(bytes).map_err(|error| {
            if self.0.failure.borrow().is_none() {
                *self.0.failure.borrow_mut() = Some(error);
            }
            filament_exact::ReservationDenied
        })
    }
}

impl IntegerDecimalBudget for IntegerProvision<'_, '_> {
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        let result = usize::try_from(units)
            .map_err(|_| ModelKeyError::SizeOverflow)
            .and_then(|units| self.0.work(units));
        result.map_err(|error| {
            if self.0.failure.borrow().is_none() {
                *self.0.failure.borrow_mut() = Some(error);
            }
            filament_exact::ReservationDenied
        })
    }
}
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
                        fsl_eval::simulation::EncodingRefusal::Allocation {
                            requested: capacity,
                        },
                    ))
                })?;
        }
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{ReferenceCodecError, ReferenceFailure, Scope};
    use filament_exact::{
        Cancel, Integer, IntegerDecimalBudget, Meter, Reservation, ReservationDenied,
    };
    use fsl_eval::simulation::model::{ModelKeyBudget, ModelKeyError, ModelRestoreBudget};
    use ix_trace_rs::trace;

    struct Budget {
        meter: Meter,
        storage_left: usize,
        work_left: u64,
        storage_used: usize,
    }

    impl Budget {
        fn new(storage_left: usize, work_left: u64) -> Self {
            Self {
                meter: Meter::new(crate::spine::default_accounting(work_left)),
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

    /// Trace: FSpec-FR-181, FSpec-FR-418-AC-11
    #[trace("TC-471", "FR-120-AC-40")]
    #[test]
    fn call_reference_adapter_uses_checked_admission_and_environment() {
        use super::{reference_fixture, ReferenceCodec};
        use filament_semantic_value::model_transition::ModelTransition;
        use fsl_eval::execution::{PrepareLimits, SuppliedBackends};
        use fsl_package::ReferenceCatalog;
        use fsl_semantics::model::intake::SelectedModels;
        use fsl_semantics::model::observation::{
            admit_current_snapshot, DocumentRef, ObservationLimits,
        };
        use serde_json::json;
        use std::collections::BTreeMap;

        let packages =
            fsl_model_intake::package_input([reference_fixture::DOMAIN_PACKAGE.as_bytes()])
                .unwrap();
        let source = fsl_foundation::SourceIdentity::new("test", "checked-call-reference");
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel Config = {:?};\nfunction keep using v(x: Config::ConfigVersion): Config::ConfigVersion pure {{ x }}\n",
            reference_fixture::PACKAGE_IDENTITY
        );
        let limits = crate::spine::SpineLimits::default();
        let compiled = crate::spine::compose(
            source,
            "checked-call.native",
            text.as_bytes(),
            &packages,
            &crate::spine::DependencyInput::default(),
            limits,
        )
        .expect("actual function checking and model admission");
        let checked = &compiled.package;
        let models = compiled.models.selected_models();
        let population = "ix://example/config-version/config_history";
        let selected = DocumentRef {
            authority: "test".to_owned(),
            identity: "checked-call-current".to_owned(),
        };
        let snapshot = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": selected.authority, "identity": selected.identity},
            "observation": "current", "anchor": {"kind": "handler", "name": "read"},
            "model": {"identity": reference_fixture::PACKAGE_IDENTITY},
            "populations": [{"population": population, "complete": true, "objects": [{
                "key": "雪call", "type": "ix://example/config-version/ConfigVersion",
                "fields": {"versionNumber": {"integer": "2"}, "parent": {"absent": {}}}
            }]}]
        });
        let provisions =
            BTreeMap::from([(selected.clone(), serde_json::to_vec(&snapshot).unwrap())]);
        let (objects, _) = admit_current_snapshot(
            checked.checker_record().model_inputs(),
            checked.checked().scope().types(),
            &packages,
            limits.model,
            &provisions,
            &selected,
            ObservationLimits::default(),
        )
        .expect("actual call object environment");
        let [native] = objects.references() else {
            panic!("one admitted reference");
        };
        let call = crate::spine::Call::new(
            "keep".to_owned(),
            vec![crate::spine::CallArgument {
                parameter: "x".to_owned(),
                value: filament_exact::Value::Reference(native.clone()),
            }],
            crate::spine::default_accounting(1_000_000),
            filament_semantic_value::supplied_stop::SuppliedLimits::default(),
        );
        let cancel = Cancel::new();
        let outcome = crate::spine::run_compiled(
            &compiled.checked,
            &compiled.models,
            crate::spine::CallSources {
                package_name: checked.checked().package_name(),
                packages: &packages,
                model_limits: limits.model,
            },
            &call,
            &compiled.emitted_unit,
            &objects,
            &SuppliedBackends::default(),
            &PrepareLimits::default(),
            &cancel,
        )
        .expect("direct checked function execution");
        let crate::spine::CallOutcome::Completed(crate::spine::CallValue::Reference(result)) =
            outcome
        else {
            panic!("a reference-valued completed call");
        };
        assert_eq!(&result, native);
        let mut join_budget = Budget::new(1_000_000, 1_000_000);
        let catalog = ReferenceCatalog::from_checked_call(checked, models, &mut join_budget)
            .expect("genuine checked call catalog");
        assert!(catalog.package().is_none());
        assert!(catalog.model().is_none());
        let codec = ReferenceCodec::for_checked_call(&catalog, checked, models, &objects).unwrap();
        let mut storage = Budget::new(1_000_000, 1_000_000);
        // An erased core work/storage budget cannot be downcast to a model
        // simulation/restoration budget. This is the actual call adapter API.
        let budget: &mut dyn IntegerDecimalBudget = &mut storage;
        let wire = codec
            .encode_reference(&result, budget, &cancel, 64)
            .unwrap();
        assert_eq!(wire["identity"], "e99baa63616c6c");
        assert_eq!(
            codec.restore_reference(&wire, budget, &cancel, 64).unwrap(),
            result
        );
        // A genuine call-admitted reference also crosses both task-template
        // transition arms. This exercises the shared operation adapter and
        // nested refusal pointer rather than constructing catalog evidence.
        let native_text = serde_json::to_string(
            &fsl_eval::simulation::model::value_json(&filament_exact::Value::Reference(
                result.clone(),
            ))
            .unwrap(),
        )
        .unwrap();
        let transition = ModelTransition::new(
            r#"{"node":"ix://test/tasks/Task/keep","package":"test/tasks"}"#.to_owned(),
            Some(native_text.clone()),
            vec![native_text],
            filament_canonical::Limits::new(100000),
        )
        .unwrap();
        let template = crate::TaskTransitionTemplate {
            action: crate::TaskTransitionAction::Release,
            task_set: "tasks".to_owned(),
            task: "task".to_owned(),
            job_rank: 0,
            slot: 0,
            release: transition.clone(),
            source_transition: Some(transition),
            priority: Some(1),
        };
        let mut carrier_budget = Budget::new(10_000_000, 10_000_000);
        let mut carrier = codec.scope(
            &mut carrier_budget,
            &cancel,
            64,
            filament_canonical::Limits::new(100000),
        );
        let mut task_wire = carrier.encode_task_template(&template).unwrap();
        assert_eq!(
            task_wire["release"]["operation"],
            "ix://test/tasks/Task/keep"
        );
        assert_eq!(task_wire["release"]["receiver"], wire);
        assert_eq!(task_wire["source_transition"]["arguments"][0], wire);
        let restored = carrier.restore_task_template(&task_wire).unwrap();
        assert!(template.same_identity(&restored));
        let original_wire = template
            .to_wire()
            .expect("unchanged unscoped source spelling");
        assert!(template
            .same_identity(&crate::TaskTransitionTemplate::from_wire(&original_wire).unwrap()));
        task_wire["source_transition"]["arguments"][0]["identity"] = json!("FF");
        assert!(
            matches!(carrier.restore_task_template(&task_wire), Err(ReferenceCodecError::Refused { reason: ReferenceFailure::InvalidIdentity, pointer }) if pointer == "/source_transition/arguments/0/identity")
        );
        // The certificate codec transports this opaque key; this is a carrier
        // roundtrip, not a claim that its graph proves an obligation.
        let key = fsl_eval::simulation::StateKey::from_canonical_bytes(b"null".to_vec());
        let certificate = crate::ZoneCertificate {
            obligation: (),
            scale: filament_exact::Integer::from(1_i64),
            lu_bounds: crate::LuBounds {
                lower: Vec::new(),
                upper: Vec::new(),
            },
            nodes: vec![crate::CertNode {
                state_key: key.clone(),
                automaton_state: 0,
                zone: crate::Zone::zero(1),
                locked: false,
                product: None,
            }],
            edges: vec![
                crate::CertEdge {
                    from: 0,
                    to: 0,
                    transition: Some(template.release.clone()),
                    task_transition: None,
                    part: None,
                    horizon: None,
                    silent: None,
                },
                crate::CertEdge {
                    from: 0,
                    to: 0,
                    transition: None,
                    task_transition: Some(template),
                    part: None,
                    horizon: None,
                    silent: None,
                },
            ],
            initials: vec![0],
            components: None,
            non_zeno: None,
            divergence: None,
            admitted: None,
            state_graph: None,
            refinement: None,
            task_product: None,
        };
        let certificate_wire = certificate
            .to_wire_with_references(json!({}), None, &mut carrier)
            .unwrap();
        assert_eq!(certificate_wire["edges"][0]["transition"]["receiver"], wire);
        assert_eq!(
            certificate_wire["edges"][1]["transition"]["release"]["receiver"],
            wire
        );
        let (restored_certificate, identity) = crate::ZoneCertificate::from_wire_with_references(
            &certificate_wire,
            (),
            None,
            &mut carrier,
        )
        .unwrap();
        assert_eq!(
            restored_certificate.nodes[0].state_key.as_bytes(),
            key.as_bytes()
        );
        assert_eq!(
            restored_certificate
                .to_wire_with_references(identity, None, &mut carrier)
                .unwrap(),
            certificate_wire
        );
        let mut malformed_certificate = certificate_wire;
        malformed_certificate["edges"][1]["transition"]["release"]["receiver"]["identity"] =
            json!("FF");
        assert!(
            matches!(crate::ZoneCertificate::from_wire_with_references(&malformed_certificate, (), None, &mut carrier), Err(crate::ZoneCertificateReferenceError::Reference(ReferenceCodecError::Refused { reason: ReferenceFailure::InvalidIdentity, pointer })) if pointer == "/edges/1/transition/release/receiver/identity")
        );
        let foreign: SelectedModels = models.clone();
        assert!(matches!(
            ReferenceCodec::for_checked_call(&catalog, checked, &foreign, &objects),
            Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::ForeignCatalog,
                ..
            })
        ));
        let mut denied = Budget::new(0, 1_000_000);
        assert!(matches!(
            codec.encode_reference(native, &mut denied, &cancel, 64),
            Err(ReferenceCodecError::Key {
                source: ModelKeyError::Denied,
                ..
            })
        ));
        assert_eq!(denied.storage_used, 0);
    }

    /// Trace: FSpec-FR-181
    #[trace("TC-471", "FR-120-AC-39")]
    #[test]
    #[trace("FR-940-AC-62")]
    #[trace("FSpec-FR-181-AC-21")]
    fn reference_catalog_genuine_config_version_source_and_admitted_roundtrip() {
        use super::{reference_fixture, ReferenceCodec};
        use filament_checked::key::DeclarationKey;
        use filament_contract_model::NativeJoinBudget;
        use fsl_eval::model_subject::ModelInstance;
        use fsl_eval::simulation::model::{
            ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem,
            PackageModelInput, PopulationUniverse,
        };
        use fsl_package::{
            BarePackage, BareSupply, EmitLimits, ReadEqualityRows, ReadIdentityRows,
            ReferenceCatalog, V2ReadLimits,
        };
        use fsl_semantics::library::LibraryName;
        use fsl_semantics::model::accounting::ModelNormalizationLimits;
        use fsl_semantics::model::dispatch::GeneralizationClosure;
        use fsl_semantics::model::intake::admit_unit;
        use fsl_semantics::model::normalize::EffectiveView;
        use fsl_semantics::model::object_environment::ObjectEnvironment;
        use fsl_semantics::model::observation::{
            admit_current_snapshot_with_views, admitted_population_document,
            declared_type_universe_for, DocumentRef, ObservationLimits,
        };
        use fsl_semantics::model::population::{
            admit_binding, AdmissionMeter, AdmissionOutcome, PopulationAdmissionLimits,
        };
        use serde_json::{json, Value};
        use std::collections::BTreeMap;

        let mut document: Value = serde_json::from_str(reference_fixture::DOMAIN_PACKAGE).unwrap();
        // Keep creation finite while exercising the genuine operation/frame
        // path: an absent universe member becomes an admitted later object.
        let mut bounded = false;
        for declaration in document["types"].as_array_mut().unwrap() {
            if declaration["identity"]
                .as_str()
                .is_some_and(|id| id.ends_with("/VersionNumber"))
            {
                for constraint in declaration["constraints"].as_array_mut().unwrap() {
                    if constraint["keyword"] == "max" {
                        constraint["operands"]["value"] = json!("2");
                        bounded = true;
                    }
                }
            }
            if let Some(operations) = declaration
                .get_mut("operations")
                .and_then(Value::as_array_mut)
            {
                for operation in operations {
                    operation["frame"]["creates"] = json!([format!(
                        "ix://{}/ConfigVersion",
                        reference_fixture::PACKAGE_IDENTITY
                    )]);
                }
            }
        }
        assert!(
            bounded,
            "the real fixture's existing upper-bound owner is changed"
        );
        let population = document["populations"][0]["identity"]
            .as_str()
            .unwrap()
            .to_owned();
        let other_population = format!("{population}-second");
        let mut second = document["populations"][0].clone();
        second["identity"] = json!(other_population);
        second["displayName"] = json!(other_population);
        second["origin"]["generated"]["generatorIdentity"] = json!(other_population);
        second["origin"]["generated"]["inputIdentities"] = json!([other_population]);
        document["populations"].as_array_mut().unwrap().push(second);
        let bytes = serde_json::to_vec(&document).unwrap();
        let packages = fsl_model_intake::package_input([bytes.as_slice()])
            .expect("real ConfigVersion model admission");
        let source =
            fsl_foundation::SourceIdentity::new("test", "reference-catalog-config-version");
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel Config = {:?};\nfunction keep using v(x: Config::ConfigVersion): Config::ConfigVersion pure {{ x }}\n",
            reference_fixture::PACKAGE_IDENTITY
        );
        let limits = crate::spine::SpineLimits::default();
        let cancel = Cancel::new();
        let parsed = crate::spine::parse(
            &crate::spine::ParseRequest {
                source: &source,
                path: "reference.native",
                bytes: text.as_bytes(),
            },
            limits.source,
            &cancel,
        )
        .expect("real source parsing")
        .into_value();
        let models = admit_unit(&parsed.unit().selections().models, &packages, limits.model)
            .expect("real model-stage identities and retained rows");
        let compiled = crate::spine::compose(
            source,
            "reference.native",
            text.as_bytes(),
            &packages,
            &crate::spine::DependencyInput::default(),
            limits,
        )
        .expect("real source checking and S4 link");
        let checked = &compiled.package;
        let type_key = DeclarationKey {
            package: reference_fixture::PACKAGE_IDENTITY.to_owned(),
            node: format!("ix://{}/ConfigVersion", reference_fixture::PACKAGE_IDENTITY),
        };
        let selected = DocumentRef {
            authority: "test".to_owned(),
            identity: "reference-initial".to_owned(),
        };
        let object_key = "雪🙂ab";
        let objects = json!([
            {"key": "a", "type": type_key.node, "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}},
            {"key": object_key, "type": type_key.node, "fields": {"versionNumber": {"integer": "2"}, "parent": {"absent": {}}}}
        ]);
        let snapshot = json!({"format": "filament.state.snapshot/v1", "identity": {"authority": selected.authority, "identity": selected.identity}, "observation": "current", "anchor": {"kind": "initialization", "name": "start"}, "model": {"identity": reference_fixture::PACKAGE_IDENTITY}, "populations": [
            {"population": population, "complete": true, "objects": objects},
            {"population": other_population, "complete": true, "objects": []}
        ]});
        let provisions =
            BTreeMap::from([(selected.clone(), serde_json::to_vec(&snapshot).unwrap())]);
        let universes = || {
            vec![
                PopulationUniverse {
                    population: DeclarationKey {
                        package: type_key.package.clone(),
                        node: population.clone(),
                    },
                    keys: vec!["a".to_owned(), object_key.to_owned(), "created".to_owned()],
                },
                PopulationUniverse {
                    population: DeclarationKey {
                        package: type_key.package.clone(),
                        node: other_population.clone(),
                    },
                    // This runtime's second population is empty. Its genuine
                    // alternate snapshot below still supplies the adverse
                    // population binding, without adding irrelevant creation
                    // combinations to the finite transition universe.
                    keys: Vec::new(),
                },
            ]
        };
        fn request<'a>(
            input: ModelCheckInput<'a>,
            packages: &'a fsl_semantics::model::intake::ModelPackageInput,
            snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
            initial: DocumentRef,
            universes: Vec<PopulationUniverse>,
        ) -> ModelSimulationRequest<'a> {
            ModelSimulationRequest {
                input,
                packages,
                normalization: ModelNormalizationLimits::default(),
                snapshots,
                initial: vec![initial],
                universes,
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 10000,
                },
                meter: crate::spine::default_accounting(1_000_000),
                emit: EmitLimits::new(16_777_216),
            }
        }
        let system = ModelSystem::new(request(
            ModelCheckInput::source(checked),
            &packages,
            &provisions,
            selected.clone(),
            universes(),
        ))
        .expect("actual source model system");
        let emission = fsl_package::emit(
            checked,
            &fsl_package::EmitRequest::original(EmitLimits::new(16_777_216)),
        )
        .expect("genuine source emission");
        let read = fsl_package::read_evaluation_emission(
            checked,
            &emission,
            LibraryName::new(checked.checked().package_name().to_owned()).unwrap(),
            &packages,
            V2ReadLimits::bounded(16_777_216),
            EmitLimits::new(16_777_216),
            fsl_package::SourceWitnessSupplier::new(&emission),
        );
        let read = read.expect("source emission and strict package admission");
        let mut joins = NativeJoinBudget::new(10_000_000, 10_000_000);
        let source_catalog =
            ReferenceCatalog::from_source(&read, system.reference_model(), &mut joins)
                .expect("source-authenticated catalog");
        let codec =
            ReferenceCodec::new(&source_catalog, &system).expect("actual runtime owner binding");
        let native = system
            .object_reference(&type_key, object_key)
            .expect("genuine native object reference");
        let mut budget = Budget::new(16_000_000, 16_000_000);
        let wire = codec
            .encode_reference(&native, &mut budget, &cancel, 64)
            .unwrap();
        assert!(matches!(
            codec.restore_reference(&wire, &mut budget, &cancel, 64),
            Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::MissingObservation,
                pointer,
            }) if pointer == "/identity"
        ));
        let observation = system
            .observe(
                system
                    .initial_states()
                    .expect("the fixture native initial domain constructs")[0]
                    .state(),
            )
            .unwrap();
        let codec = codec.with_observation(&observation).unwrap();
        use fsl_eval::simulation::TransitionSystem;
        let check_created = |identity_codec: &ReferenceCodec<'_, '_, '_>,
                             runtime: &ModelSystem<'_>| {
            let native = runtime
                .object_reference(&type_key, "created")
                .expect("declared universe permits the future key");
            let mut budget = Budget::new(16_000_000, 16_000_000);
            let wire = identity_codec
                .encode_reference(&native, &mut budget, &cancel, 64)
                .unwrap();
            let initial = runtime
                .try_initial()
                .expect("the fixture native initial domain constructs");
            let before = runtime.observe(initial[0].state()).unwrap();
            let before_codec = ReferenceCodec::new(identity_codec.catalog, runtime)
                .unwrap()
                .with_observation(&before)
                .unwrap();
            assert!(matches!(
                before_codec.restore_reference(&wire, &mut budget, &cancel, 64),
                Err(ReferenceCodecError::Refused {
                    reason: ReferenceFailure::UnknownObject,
                    ..
                })
            ));
            let after = runtime
                .successors(&initial[0])
                .expect("finite genuine creation frame expands")
                .successors
                .into_iter()
                .map(|(_, state)| state)
                .find(|state| {
                    state.state().populations[&DeclarationKey {
                        package: type_key.package.clone(),
                        node: population.clone(),
                    }]
                        .contains_key("created")
                })
                .expect("the actual operation creates the key in a later state");
            let after = runtime.observe(after.state()).unwrap();
            let after_codec = ReferenceCodec::new(identity_codec.catalog, runtime)
                .unwrap()
                .with_observation(&after)
                .unwrap();
            assert_eq!(
                after_codec
                    .restore_reference(&wire, &mut budget, &cancel, 64)
                    .unwrap(),
                native
            );
            assert!(
                matches!(
                    before_codec.restore_reference(&wire, &mut budget, &cancel, 64),
                    Err(ReferenceCodecError::Refused {
                        reason: ReferenceFailure::UnknownObject,
                        ..
                    })
                ),
                "later membership does not leak into the earlier observation"
            );
        };
        check_created(&codec, &system);

        let absent = system
            .object_reference(&type_key, "absent-from-snapshot")
            .unwrap();
        let absent_wire = codec
            .encode_reference(&absent, &mut budget, &cancel, 64)
            .unwrap();
        assert!(matches!(
            codec.restore_reference(&absent_wire, &mut budget, &cancel, 64),
            Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::UnknownObject,
                pointer,
            }) if pointer == "/identity"
        ));
        assert_eq!(wire["identity"], "e99baaf09f99826162");
        assert_eq!(
            wire["object_type"],
            json!({"owner_effective_type": null, "original": {
                "package": reference_fixture::PACKAGE_IDENTITY,
                "node": "ix://example/config-version/ConfigVersion"
            }})
        );
        assert_eq!(
            codec
                .restore_reference(&wire, &mut budget, &cancel, 64)
                .unwrap(),
            native
        );
        let universe = declared_type_universe_for(
            checked.checker_record().model_inputs(),
            &packages,
            limits.model,
            &type_key,
        )
        .unwrap()
        .unwrap()
        .1;
        assert_eq!(native.universe(), &universe);
        let initial = system
            .reference_model()
            .admit_initial(&provisions, &selected, ObservationLimits::default())
            .unwrap()
            .0;
        let before = system.state_key_of(&initial).unwrap().0;
        let native_json: Value = serde_json::from_str(
            &fsl_eval::simulation::model::reference_canonical_text(&native).unwrap(),
        )
        .unwrap();
        let nested = json!({"type": "option", "value": {"type": "tuple", "name": "Carrier", "components": [native_json]}});
        let encoded = codec
            .encode_value(&nested, &mut budget, &cancel, 64)
            .unwrap();
        assert_eq!(
            codec
                .restore_value(&encoded, &mut budget, &cancel, 64)
                .unwrap(),
            nested
        );
        let operation_node = document["types"]
            .as_array()
            .unwrap()
            .iter()
            .flat_map(|ty| ty["operations"].as_array().into_iter().flatten())
            .find(|operation| operation["name"] == "attemptUpdate")
            .unwrap()["identity"]
            .as_str()
            .unwrap()
            .to_owned();
        let operation = fsl_eval::simulation::model::operation_identity_text(&DeclarationKey {
            package: type_key.package.clone(),
            node: operation_node,
        })
        .unwrap();
        let transition = filament_semantic_value::model_transition::ModelTransition::new(
            operation,
            Some(fsl_eval::simulation::model::reference_canonical_text(&native).unwrap()),
            vec![canonical_text_for_test(&nested)],
            filament_canonical::Limits::new(100000),
        )
        .unwrap();
        let encoded = codec
            .encode_transition(&transition, &mut budget, &cancel, 64)
            .unwrap();
        // FR-120-AC-40: the codec writes the operation node URI.
        assert_eq!(
            encoded["operation"],
            "ix://example/config-version/ConfigVersion/attemptUpdate"
        );
        assert_eq!(
            codec
                .restore_transition(
                    &encoded,
                    &mut budget,
                    &cancel,
                    64,
                    filament_canonical::Limits::new(100000)
                )
                .unwrap(),
            transition
        );
        // FR-120-AC-40: the codec writes the name identity `"tick"` as the
        // bare name and reads it back as that identity.
        let named = filament_semantic_value::model_transition::ModelTransition::new(
            r#""tick""#.to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(100000),
        )
        .unwrap();
        let named_wire = codec
            .encode_transition(&named, &mut budget, &cancel, 64)
            .unwrap();
        assert_eq!(named_wire["operation"], "tick");
        assert_eq!(
            codec
                .restore_transition(
                    &named_wire,
                    &mut budget,
                    &cancel,
                    64,
                    filament_canonical::Limits::new(100000)
                )
                .unwrap(),
            named
        );
        // FR-120-AC-39: a literal spelling is a name, and no other member than
        // a string is read, an object among them.
        let mut restore_written = |operation: Value| {
            let mut written = encoded.clone();
            written["operation"] = operation;
            codec.restore_transition(
                &written,
                &mut budget,
                &cancel,
                64,
                filament_canonical::Limits::new(100000),
            )
        };
        for name in ["tick", "true", "false", "null", "1", "[1]"] {
            assert_eq!(
                restore_written(json!(name)).unwrap().operation(),
                format!("\"{name}\"")
            );
        }
        // FR-120-AC-40: the codec of a model owns its package, so a URI no
        // operation of the package has is refused.
        assert!(matches!(
            restore_written(json!("ix://a/b/C/d")),
            Err(super::ReferenceCodecError::Refused {
                reason: super::ReferenceFailure::MalformedWire,
                ..
            })
        ));
        for other in [
            json!({"name": "tick"}),
            json!(""),
            json!(r#""""#),
            json!(true),
            json!(1),
            json!([1]),
            json!(null),
        ] {
            assert!(matches!(
                restore_written(other),
                Err(super::ReferenceCodecError::Refused {
                    reason: super::ReferenceFailure::MalformedWire,
                    ..
                })
            ));
        }
        // FR-120-AC-39: the restore reads the whole closed transition.
        for (member, replacement) in [
            ("receiver", None),
            ("arguments", None),
            ("receiver", Some(json!(1))),
            ("receiver", Some(json!("c1"))),
        ] {
            let mut written = encoded.clone();
            let members = written.as_object_mut().expect("an object");
            match &replacement {
                Some(replacement) => members.insert(member.to_owned(), replacement.clone()),
                None => members.remove(member),
            };
            let refused = codec.restore_transition(
                &written,
                &mut budget,
                &cancel,
                64,
                filament_canonical::Limits::new(100000),
            );
            assert!(
                matches!(
                    refused,
                    Err(super::ReferenceCodecError::Refused {
                        reason: super::ReferenceFailure::MalformedWire,
                        ..
                    })
                ),
                "{member} {replacement:?}"
            );
        }
        assert_eq!(system.state_key_of(&initial).unwrap().0, before);
        let (environment, _, views) = admit_current_snapshot_with_views(
            checked.checker_record().model_inputs(),
            checked.checked().scope().types(),
            &packages,
            limits.model,
            &provisions,
            &selected,
            ObservationLimits::default(),
        )
        .expect("genuine admitted population bindings");
        let selection = ModelInstance {
            population: DeclarationKey {
                package: type_key.package.clone(),
                node: population.clone(),
            },
            key: object_key.to_owned(),
        };
        let bind = |environment: &ObjectEnvironment, views: &[EffectiveView], population: &str| {
            let key = DeclarationKey {
                package: type_key.package.clone(),
                node: population.to_owned(),
            };
            let view = views
                .iter()
                .find(|view| view.population(&key).is_some())
                .expect("the admitted snapshot retains its population view");
            let document = admitted_population_document(
                view,
                checked.checked().scope().types(),
                environment,
                &fsl_semantics::model::key::PopulationKey::decode(population.to_owned()),
                &["a", object_key],
            )
            .expect("population facts come from the admitted snapshot");
            let mut admission = AdmissionMeter::new(PopulationAdmissionLimits::default());
            match admit_binding(
                view,
                &document,
                &key,
                GeneralizationClosure::Closed,
                None,
                &mut admission,
            ) {
                AdmissionOutcome::Admitted(binding) => binding,
                other => panic!("the actual snapshot population binds: {other:?}"),
            }
        };
        let binding = bind(&environment, &views, &population);
        let alternate_ref = DocumentRef {
            authority: selected.authority.clone(),
            identity: "reference-alternate".to_owned(),
        };
        let mut alternate = snapshot.clone();
        alternate["identity"]["identity"] = json!(alternate_ref.identity);
        alternate["populations"][0]["objects"] = json!([]);
        alternate["populations"][1]["objects"] = objects;
        let alternate_provisions = BTreeMap::from([(
            alternate_ref.clone(),
            serde_json::to_vec(&alternate).unwrap(),
        )]);
        let (alternate_environment, _, alternate_views) = admit_current_snapshot_with_views(
            checked.checker_record().model_inputs(),
            checked.checked().scope().types(),
            &packages,
            limits.model,
            &alternate_provisions,
            &alternate_ref,
            ObservationLimits::default(),
        )
        .expect("other population's genuine snapshot admission");
        let other_binding = bind(&alternate_environment, &alternate_views, &other_population);
        assert_eq!(binding.universe(), other_binding.universe());
        // A genuine binding from another admitted snapshot is not evidence
        // that this consuming observation contains the same object there.
        let other_selection = ModelInstance {
            population: DeclarationKey {
                package: type_key.package.clone(),
                node: other_population.clone(),
            },
            key: object_key.to_owned(),
        };
        assert!(matches!(
            codec.restore_over_binding(
                &wire,
                Some(&other_selection),
                &other_binding,
                &mut budget,
                &cancel,
                64
            ),
            Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::WrongPopulation,
                ..
            })
        ));
        assert_eq!(
            codec
                .restore_over_binding(&wire, Some(&selection), &binding, &mut budget, &cancel, 64)
                .unwrap(),
            selection
        );
        assert!(matches!(
            codec.restore_over_binding(&wire, None, &binding, &mut budget, &cancel, 64),
            Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::MissingPopulation,
                ..
            })
        ));
        assert!(matches!(
            codec.restore_over_binding(
                &wire,
                Some(&selection),
                &other_binding,
                &mut budget,
                &cancel,
                64
            ),
            Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::WrongPopulation,
                ..
            })
        ));
        let identities = fsl_package::identity_rows(&emission, read.admitted(), &mut joins)
            .expect("actual emitted identity witness");
        let equality = fsl_package::equality_witness(&emission, read.admitted(), &mut joins)
            .expect("actual emitted equality witness");
        let identity_bytes = identities.to_bytes(read.admitted()).unwrap();
        let equality_bytes = equality.to_bytes(read.admitted()).unwrap();
        let identities = ReadIdentityRows::read(&identity_bytes, read.admitted(), &mut joins)
            .expect("the genuine identity bytes authenticate against their admitted owner");
        let equality = ReadEqualityRows::read(&equality_bytes, read.admitted())
            .expect("the genuine equality bytes authenticate against their admitted owner");
        let bare = BarePackage::new(read.admitted())
            .with_canonical_bytes(read.canonical_bytes())
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &mut joins,
            )
            .expect("the actual emitted supply joins on the same finite native budget");
        let package_input = PackageModelInput::of(&bare, &packages, limits.model)
            .expect("real admitted package model input");
        let package_system = ModelSystem::new(request(
            package_input.input(),
            &packages,
            &provisions,
            selected.clone(),
            universes(),
        ))
        .expect("actual admitted-route system");
        let admitted_catalog = ReferenceCatalog::from_admitted(
            read.admitted(),
            &models,
            package_system.reference_model(),
            &mut joins,
        )
        .expect("model-stage authenticated admitted catalog");
        let package_observation = package_system
            .observe(
                package_system
                    .initial_states()
                    .expect("the fixture native initial domain constructs")[0]
                    .state(),
            )
            .unwrap();
        assert!(matches!(
            ReferenceCodec::new(&source_catalog, &system)
                .unwrap()
                .with_observation(&package_observation),
            Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::ForeignObservation,
                ..
            })
        ));
        let admitted_codec = ReferenceCodec::new(&admitted_catalog, &package_system)
            .unwrap()
            .with_observation(&package_observation)
            .unwrap();
        check_created(&admitted_codec, &package_system);
        assert_eq!(
            admitted_codec
                .encode_reference(&native, &mut budget, &cancel, 64)
                .unwrap(),
            wire
        );
        assert_eq!(
            admitted_codec
                .restore_reference(&wire, &mut budget, &cancel, 64)
                .unwrap(),
            native
        );
        assert!(matches!(
            admitted_codec.restore_reference(&absent_wire, &mut budget, &cancel, 64),
            Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::UnknownObject,
                pointer,
            }) if pointer == "/identity"
        ));
        assert!(matches!(
            ReferenceCodec::new(&admitted_catalog, &system),
            Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::ForeignCatalog,
                ..
            })
        ));
    }

    fn canonical_text_for_test(value: &serde_json::Value) -> String {
        String::from_utf8(
            filament_canonical::to_vec(value, filament_canonical::Limits::new(100000)).unwrap(),
        )
        .unwrap()
    }

    pub(super) fn with_carrier_codec(check: impl FnOnce(&super::ReferenceCodec<'_, '_, '_>)) {
        use fsl_model_intake::package_input;
        use fsl_semantics::model::observation::{
            admit_current_snapshot, DocumentRef, ObservationLimits,
        };
        use serde_json::json;

        let packages =
            fsl_model_intake::package_input([super::reference_fixture::DOMAIN_PACKAGE.as_bytes()])
                .expect("fixture model package");
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel Config = {:?};\nfunction keep using v(x: Config::ConfigVersion): Config::ConfigVersion pure {{ x }}\n",
            super::reference_fixture::PACKAGE_IDENTITY
        );
        let limits = crate::spine::SpineLimits::default();
        let compiled = crate::spine::compose(
            fsl_foundation::SourceIdentity::new("test", "carrier-resources"),
            "carrier-resources.native",
            source.as_bytes(),
            &packages,
            &crate::spine::DependencyInput::default(),
            limits,
        )
        .expect("checked native model and function");
        let selected = DocumentRef {
            authority: "test".to_owned(),
            identity: "carrier-current".to_owned(),
        };
        let snapshot = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": selected.authority, "identity": selected.identity},
            "observation": "current", "anchor": {"kind": "handler", "name": "read"},
            "model": {"identity": super::reference_fixture::PACKAGE_IDENTITY},
            "populations": [{"population": "ix://example/config-version/config_history",
                "complete": true, "objects": [{"key": "carrier",
                    "type": "ix://example/config-version/ConfigVersion",
                    "fields": {"versionNumber": {"integer": "2"}, "parent": {"absent": {}}}}]}]
        });
        let provisions = std::collections::BTreeMap::from([(
            selected.clone(),
            serde_json::to_vec(&snapshot).unwrap(),
        )]);
        let checked = &compiled.package;
        let models = compiled.models.selected_models();
        let (objects, _) = admit_current_snapshot(
            checked.checker_record().model_inputs(),
            checked.checked().scope().types(),
            &packages,
            limits.model,
            &provisions,
            &selected,
            ObservationLimits::default(),
        )
        .expect("authentic call object environment");
        let mut joins = Budget::new(1_000_000, 1_000_000);
        let catalog = fsl_package::ReferenceCatalog::from_checked_call(checked, models, &mut joins)
            .expect("authentic checked-call catalog");
        let codec = super::ReferenceCodec::for_checked_call(&catalog, checked, models, &objects)
            .expect("catalog and environment agree");
        check(&codec);
    }

    fn assert_complete_carrier_limit(
        codec: &super::ReferenceCodec<'_, '_, '_>,
        expected: &serde_json::Value,
        mut encode: impl FnMut(
            &mut super::ReferenceScope<'_, '_, '_, '_>,
        ) -> Result<serde_json::Value, ReferenceCodecError>,
    ) {
        let bytes = filament_canonical::to_vec(expected, filament_canonical::Limits::new(u64::MAX))
            .expect("independent complete wire oracle");
        let size = u64::try_from(bytes.len()).unwrap();
        let cancel = Cancel::new();
        let mut exact = Budget::new(10_000_000, 10_000_000);
        let mut scope = codec.scope(
            &mut exact,
            &cancel,
            64,
            filament_canonical::Limits::new(size),
        );
        for _ in 0..2 {
            let actual = encode(&mut scope).expect("the complete root fits exactly");
            assert_eq!(actual, *expected);
            assert_eq!(
                filament_canonical::to_vec(&actual, filament_canonical::Limits::new(size)).unwrap(),
                bytes,
            );
        }
        drop(scope);
        assert!(exact.storage_used > 0);
        assert!(exact.work_left < 10_000_000);
        let mut once = Budget::new(10_000_000, 10_000_000);
        encode(&mut codec.scope(
            &mut once,
            &cancel,
            64,
            filament_canonical::Limits::new(size),
        ))
        .expect("one independently returned carrier");
        assert_eq!(exact.storage_used, 2 * once.storage_used);
        assert_eq!(
            10_000_000 - exact.work_left,
            2 * (10_000_000 - once.work_left)
        );
        let mut short = Budget::new(10_000_000, 10_000_000);
        let mut scope = codec.scope(
            &mut short,
            &cancel,
            64,
            filament_canonical::Limits::new(size - 1),
        );
        let error = encode(&mut scope).expect_err("whole-root bytes exceed N-1");
        let ReferenceCodecError::Key {
            source: ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::Limit(limit)),
            pointer,
        } = error
        else {
            panic!("expected typed carrier byte limit, got {error:?}");
        };
        assert_eq!(
            limit.setting(),
            fsl_foundation::setting::Setting::IdentityInputBytes
        );
        assert_eq!(limit.configured_bound(), size - 1);
        assert_eq!(limit.actual(), u128::from(size));
        assert_eq!(pointer, "");
    }

    #[trace("FSpec-FR-181-AC-21", "FR-741-AC-7", "FR-286-AC-41")]
    #[test]
    fn every_reference_purpose_preserves_the_effective_declaration_and_exact_identity() {
        use super::ReferencePurpose;
        use serde_json::json;

        let provider: serde_json::Value = serde_json::from_slice(
            filament_specification::published_file("proposals/backend-provider-v1/schema.json")
                .expect("published backend-provider schema"),
        )
        .unwrap();
        let package: serde_json::Value = serde_json::from_slice(
            filament_specification::published_file("proposals/checked-package-v2/schema.json")
                .expect("published checked-package schema"),
        )
        .unwrap();
        let schema = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .with_document("urn:filament:backend-provider:v1".to_owned(), provider)
            .with_document("urn:filament:checked-package:v2".to_owned(), package)
            .compile(&json!({"$ref": "urn:filament:backend-provider:v1#/$defs/TypedValue"}))
            .unwrap();
        with_carrier_codec(|codec| {
            let native = json!({"type": "reference", "identity": "carrier",
                "universe": {"package": super::reference_fixture::PACKAGE_IDENTITY,
                    "path": ["model", "object_type", "ix://example/config-version/ConfigVersion"],
                    "ordinal": 0},
                "object_type": {"owner_effective_type": null, "original": {
                    "package": super::reference_fixture::PACKAGE_IDENTITY,
                    "node": "ix://example/config-version/ConfigVersion"}}});
            for (name, purpose, hex_input, native_output) in [
                ("encode", ReferencePurpose::Encode, false, false),
                (
                    "encode native wire",
                    ReferencePurpose::EncodeWire,
                    true,
                    false,
                ),
                ("restore", ReferencePurpose::Restore, true, true),
                (
                    "inspect backend",
                    ReferencePurpose::InspectBackend,
                    true,
                    false,
                ),
            ] {
                for (text, hex) in [
                    ("carrier", "63617272696572"),
                    ("雪🙂ab", "e99baaf09f99826162"),
                    ("6162", "36313632"),
                ] {
                    let mut input = native.clone();
                    input["identity"] = json!(if hex_input { hex } else { text });
                    let mut expected = native.clone();
                    expected["identity"] = json!(if native_output { text } else { hex });
                    let cancel = Cancel::new();
                    let mut budget = Budget::new(16_000_000, 16_000_000);
                    let mut scope = codec.scope(
                        &mut budget,
                        &cancel,
                        64,
                        filament_canonical::Limits::new(1_000_000),
                    );
                    let actual = codec
                        .reference_for(&input, purpose, &mut scope.scope)
                        .unwrap();
                    assert_eq!(actual, expected, "{name}: {text}");
                    if !native_output {
                        assert!(schema.is_valid(&actual), "{name}: {actual}");
                    }
                }
            }
            let super::ReferenceRuntime::Call(objects) = &codec.runtime else {
                panic!("genuine checked-call environment");
            };
            let mut wire = native;
            wire["identity"] = json!("63617272696572");
            let mut budget = Budget::new(16_000_000, 16_000_000);
            let restored = codec
                .restore_reference(&wire, &mut budget, &Cancel::new(), 64)
                .unwrap();
            assert_eq!(
                &restored,
                &objects.references()[0],
                "native owner identity is preserved"
            );
        });
    }

    #[trace("FSpec-FR-181-AC-21", "FR-741-AC-7", "FR-286-AC-41")]
    #[test]
    fn every_reference_purpose_refuses_wrong_effective_identity_universe_and_resources() {
        use super::ReferencePurpose;
        use filament_exact::CancelCause;
        use serde_json::json;

        with_carrier_codec(|codec| {
            let effective = json!({"owner_effective_type": null, "original": {
                "package": super::reference_fixture::PACKAGE_IDENTITY,
                "node": "ix://example/config-version/ConfigVersion"}});
            let universe = json!({"package": super::reference_fixture::PACKAGE_IDENTITY,
                "path": ["model", "object_type", "ix://example/config-version/ConfigVersion"],
                "ordinal": 0});
            for (name, purpose, identity) in [
                ("encode", ReferencePurpose::Encode, "carrier"),
                (
                    "encode native wire",
                    ReferencePurpose::EncodeWire,
                    "63617272696572",
                ),
                ("restore", ReferencePurpose::Restore, "63617272696572"),
                (
                    "inspect backend",
                    ReferencePurpose::InspectBackend,
                    "63617272696572",
                ),
            ] {
                let valid = json!({"type": "reference", "identity": identity,
                    "universe": universe, "object_type": effective});
                let mut unknown = effective.clone();
                unknown["original"]["node"] = json!("ix://example/config-version/Unknown");
                let mut foreign_package = effective.clone();
                foreign_package["original"]["package"] = json!("foreign");
                let mut foreign_owner = effective.clone();
                foreign_owner["owner_effective_type"] = effective.clone();
                for (case, replacement, reason) in [
                    (
                        "obsolete node",
                        universe.clone(),
                        ReferenceFailure::MalformedWire,
                    ),
                    (
                        "missing original",
                        json!({"owner_effective_type": null}),
                        ReferenceFailure::MalformedWire,
                    ),
                    (
                        "unknown member",
                        json!({"original": effective["original"], "owner_effective_type": null, "extra": null}),
                        ReferenceFailure::MalformedWire,
                    ),
                    (
                        "unknown original member",
                        json!({"original": {"package": "example/config-version", "node": "ix://example/config-version/ConfigVersion", "extra": null}, "owner_effective_type": null}),
                        ReferenceFailure::MalformedWire,
                    ),
                    (
                        "empty node",
                        json!({"original": {"package": "example/config-version", "node": ""}, "owner_effective_type": null}),
                        ReferenceFailure::MalformedWire,
                    ),
                    (
                        "malformed owner",
                        json!({"original": effective["original"], "owner_effective_type": 1}),
                        ReferenceFailure::MalformedWire,
                    ),
                    (
                        "unknown declaration",
                        unknown,
                        ReferenceFailure::UnknownDeclaration,
                    ),
                    (
                        "foreign package",
                        foreign_package,
                        ReferenceFailure::UnknownDeclaration,
                    ),
                    (
                        "foreign effective owner",
                        foreign_owner,
                        ReferenceFailure::UnknownDeclaration,
                    ),
                ] {
                    let mut input = valid.clone();
                    input["object_type"] = replacement;
                    let cancel = Cancel::new();
                    let mut budget = Budget::new(16_000_000, 16_000_000);
                    let mut scope = codec.scope(
                        &mut budget,
                        &cancel,
                        64,
                        filament_canonical::Limits::new(1_000_000),
                    );
                    let error = codec
                        .reference_for(&input, purpose, &mut scope.scope)
                        .unwrap_err();
                    assert_eq!(
                        error,
                        ReferenceCodecError::Refused {
                            reason,
                            pointer: "/object_type".to_owned()
                        },
                        "{name}: {case}"
                    );
                }
                for (member, replacement, reason) in [
                    (
                        "universe",
                        json!({"package": "foreign", "path": ["other"], "ordinal": 0}),
                        ReferenceFailure::IncompatibleUniverse,
                    ),
                    (
                        "universe",
                        effective.clone(),
                        ReferenceFailure::MalformedWire,
                    ),
                    ("identity", json!(""), ReferenceFailure::InvalidIdentity),
                    ("identity", json!(1), ReferenceFailure::MalformedWire),
                ] {
                    let mut input = valid.clone();
                    input[member] = replacement;
                    let cancel = Cancel::new();
                    let mut budget = Budget::new(16_000_000, 16_000_000);
                    let mut scope = codec.scope(
                        &mut budget,
                        &cancel,
                        64,
                        filament_canonical::Limits::new(1_000_000),
                    );
                    assert_eq!(
                        codec
                            .reference_for(&input, purpose, &mut scope.scope)
                            .unwrap_err(),
                        ReferenceCodecError::Refused {
                            reason,
                            pointer: format!("/{member}")
                        },
                        "{name}: {member}"
                    );
                }
                for (storage, work) in [(0, 16_000_000), (16_000_000, 0)] {
                    let cancel = Cancel::new();
                    let mut budget = Budget::new(storage, work);
                    let mut scope = codec.scope(
                        &mut budget,
                        &cancel,
                        64,
                        filament_canonical::Limits::new(1_000_000),
                    );
                    assert!(
                        matches!(
                            codec.reference_for(&valid, purpose, &mut scope.scope),
                            Err(ReferenceCodecError::Key {
                                source: ModelKeyError::Denied,
                                ..
                            })
                        ),
                        "{name}"
                    );
                }
                let cancel = Cancel::new();
                cancel.cancel(CancelCause::Deadline);
                let mut budget = Budget::new(16_000_000, 16_000_000);
                let mut scope = codec.scope(
                    &mut budget,
                    &cancel,
                    64,
                    filament_canonical::Limits::new(1_000_000),
                );
                assert!(
                    matches!(
                        codec.reference_for(&valid, purpose, &mut scope.scope),
                        Err(ReferenceCodecError::Key {
                            source: ModelKeyError::Cancelled(CancelCause::Deadline),
                            ..
                        })
                    ),
                    "{name}"
                );
            }
        });
    }

    #[trace("FR-940-AC-61", "FR-940-AC-62", "FR-628-AC-4", "FSpec-FR-181-AC-21")]
    #[test]
    fn source_object_catalogs_borrow_genuine_rows_on_checked_and_admitted_routes() {
        use super::ReferenceCodec;
        use fsl_eval::simulation::model::{
            ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem,
            PackageModelInput, PopulationUniverse,
        };
        use fsl_package::{
            BarePackage, BareSupply, EmitLimits, ReadEqualityRows, ReadIdentityRows,
            ReferenceCatalog, ReferenceCatalogError, V2ReadLimits,
        };
        use fsl_semantics::model::accounting::{
            ModelNormalizationLimits, NormalizationChargePoint, NormalizationLimitKind,
        };
        use fsl_semantics::model::domain_package::DomainPackageRecord;
        use fsl_semantics::model::observation::{
            DocumentProvision, DocumentRef, ObservationLimits,
        };
        use serde_json::json;

        let packages = fsl_model_intake::package_input(std::iter::empty::<&[u8]>()).unwrap();
        let text = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nobject Base { population bases; }\nobject Derived extends Base {}\nfunction keep using v(x: Derived): Derived pure { x }\n";
        let compile = |text: &str| {
            crate::spine::compose_in_mode(
                fsl_foundation::SourceIdentity::new("test", "source-catalog"),
                "source.native",
                text.as_bytes(),
                &packages,
                &crate::spine::DependencyInput::default(),
                crate::spine::SpineLimits::default(),
                crate::spine::ComposeModes {
                    check_mode: Some(filament_semantic_value::checking::CheckMode::Linked),
                    function_modes: &std::collections::BTreeMap::new(),
                },
            )
            .unwrap()
        };
        let compiled = compile(text);
        let checked = &compiled.package;
        let source = &checked.checker_record().source_packages()[0];
        let population = source
            .records
            .iter()
            .find_map(|record| match record {
                DomainPackageRecord::Population(population) => Some(population.key.clone()),
                _ => None,
            })
            .unwrap();
        let derived = source
            .records
            .iter()
            .find_map(|record| match record {
                DomainPackageRecord::ObjectType(object)
                    if object.key.node.ends_with("/Derived") =>
                {
                    Some(object.key.clone())
                }
                _ => None,
            })
            .unwrap();
        let selected = DocumentRef {
            authority: "test".into(),
            identity: "source-current".into(),
        };
        let snapshot = json!({"format": "filament.state.snapshot/v1",
            "identity": {"authority": selected.authority, "identity": selected.identity},
            "observation": "current",
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [{"population": "bases", "complete": true,
                "objects": [{"key": "c", "type": "Derived", "fields": {}}]}]});
        let provisions = std::collections::BTreeMap::from([(
            selected.clone(),
            serde_json::to_vec(&snapshot).unwrap(),
        )]);
        fn request<'a>(
            input: ModelCheckInput<'a>,
            packages: &'a fsl_semantics::model::intake::ModelPackageInput,
            snapshots: &'a DocumentProvision,
            initial: Vec<DocumentRef>,
            universes: Vec<PopulationUniverse>,
        ) -> ModelSimulationRequest<'a> {
            ModelSimulationRequest {
                input,
                packages,
                normalization: ModelNormalizationLimits::default(),
                snapshots,
                initial,
                universes,
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 10000,
                },
                meter: crate::spine::default_accounting(1_000_000),
                emit: EmitLimits::new(16_777_216),
            }
        }
        let system = ModelSystem::new(request(
            ModelCheckInput::source(checked),
            &packages,
            &provisions,
            vec![selected],
            vec![PopulationUniverse {
                population,
                keys: vec!["c".into()],
            }],
        ))
        .unwrap();
        let owner = system
            .reference_normalized_models()
            .iter()
            .find(|owner| {
                owner.view().model_selection().identity == source.model_selection.identity
            })
            .unwrap();
        let before = owner.consumed(NormalizationLimitKind::WorkUnits);
        let mut joins = fsl_package::NativeJoinBudget::new(10_000_000, 10_000_000);
        let catalog =
            ReferenceCatalog::from_checked_model(checked, system.reference_model(), &mut joins)
                .unwrap();
        assert!(owner.consumed(NormalizationLimitKind::WorkUnits) > before);
        let declaration = catalog
            .declarations()
            .iter()
            .find(|declaration| declaration.key() == &derived)
            .unwrap();
        let original = owner
            .exact_declaration_rows()
            .iter()
            .find(|row| row.original_identity.as_ref() == derived.node)
            .unwrap();
        assert!(
            std::ptr::eq(declaration.node(), &original.structural_node),
            "borrow the original producer row"
        );
        assert!(std::ptr::eq(
            declaration.normalization_owner().unwrap(),
            owner
        ));
        let native = system.object_reference(&derived, "c").unwrap();
        let cancel = Cancel::new();
        let observation = system
            .observe(
                system
                    .initial_states()
                    .expect("the initial states construct")[0]
                    .state(),
            )
            .unwrap();
        let codec = ReferenceCodec::new(&catalog, &system)
            .unwrap()
            .with_observation(&observation)
            .unwrap();
        let mut budget = Budget::new(16_000_000, 16_000_000);
        let wire = codec
            .encode_reference(&native, &mut budget, &cancel, 64)
            .unwrap();
        assert_eq!(
            wire["object_type"],
            json!({"original": {"package": derived.package, "node": derived.node}, "owner_effective_type": null})
        );
        assert_eq!(
            codec
                .restore_reference(&wire, &mut budget, &cancel, 64)
                .unwrap(),
            native
        );

        let foreign = compile(&text.replace("Derived", "Other"));
        let foreign_catalog = ReferenceCatalog::from_checked_model(
            &foreign.package,
            system.reference_model(),
            &mut joins,
        )
        .unwrap();
        assert!(
            foreign_catalog
                .declarations()
                .iter()
                .all(|declaration| declaration.key() != &derived),
            "an unrelated checked source grants no Derived declaration"
        );
        assert!(matches!(
            ReferenceCodec::new(&foreign_catalog, &system),
            Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::ForeignCatalog,
                ..
            })
        ));
        let mut denied = fsl_package::NativeJoinBudget::new(10_000_000, 0);
        assert!(matches!(
            ReferenceCatalog::from_checked_model(checked, system.reference_model(), &mut denied),
            Err(ReferenceCatalogError::Denied(_))
        ));

        let emission = fsl_package::emit(
            checked,
            &fsl_package::EmitRequest::original(EmitLimits::new(16_777_216)),
        )
        .unwrap();
        let read = fsl_package::read_evaluation_emission(
            checked,
            &emission,
            fsl_semantics::library::LibraryName::new(checked.checked().package_name().to_owned())
                .unwrap(),
            &packages,
            V2ReadLimits::bounded(16_777_216),
            EmitLimits::new(16_777_216),
            fsl_package::SourceWitnessSupplier::new(&emission),
        )
        .unwrap();
        let identities =
            fsl_package::identity_rows(&emission, read.admitted(), &mut joins).unwrap();
        let equality =
            fsl_package::equality_witness(&emission, read.admitted(), &mut joins).unwrap();
        let identity_bytes = identities.to_bytes(read.admitted()).unwrap();
        let equality_bytes = equality.to_bytes(read.admitted()).unwrap();
        let identities =
            ReadIdentityRows::read(&identity_bytes, read.admitted(), &mut joins).unwrap();
        let equality = ReadEqualityRows::read(&equality_bytes, read.admitted()).unwrap();
        let bare = BarePackage::new(read.admitted())
            .with_canonical_bytes(read.canonical_bytes())
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &mut joins,
            )
            .unwrap();
        let input = PackageModelInput::of_source_objects(
            &bare,
            &packages,
            ModelNormalizationLimits::default(),
        )
        .unwrap();
        // Source identity rows rebuild types, not populations. This genuine
        // admitted runtime can encode a native declaration reference; it has
        // no observation granting restoration of an object.
        let admitted_provisions = DocumentProvision::new();
        let admitted = ModelSystem::new(request(
            input.input(),
            &packages,
            &admitted_provisions,
            Vec::new(),
            Vec::new(),
        ))
        .unwrap();
        let admitted_catalog =
            ReferenceCatalog::from_bare_model(&bare, admitted.reference_model(), &mut joins)
                .unwrap();
        let admitted_owner = admitted
            .reference_normalized_models()
            .iter()
            .find(|owner| {
                owner.view().model_selection().identity == source.model_selection.identity
            })
            .unwrap();
        let declaration = admitted_catalog
            .declarations()
            .iter()
            .find(|declaration| declaration.key() == &derived)
            .unwrap();
        assert!(std::ptr::eq(
            declaration.normalization_owner().unwrap(),
            admitted_owner
        ));
        let original = admitted_owner
            .exact_declaration_rows()
            .iter()
            .find(|row| row.original_identity.as_ref() == derived.node)
            .unwrap();
        assert!(std::ptr::eq(declaration.node(), &original.structural_node));
        assert_eq!(admitted.object_reference(&derived, "c").unwrap(), native);
        let admitted_codec = ReferenceCodec::new(&admitted_catalog, &admitted).unwrap();
        assert_eq!(
            admitted_codec
                .encode_reference(&native, &mut budget, &cancel, 64)
                .unwrap(),
            wire
        );
        assert!(matches!(
            admitted_codec.restore_reference(&wire, &mut budget, &cancel, 64),
            Err(ReferenceCodecError::Refused {
                reason: ReferenceFailure::MissingObservation,
                ..
            })
        ));
        let mut denied = fsl_package::NativeJoinBudget::new(10_000_000, 0);
        assert!(matches!(
            ReferenceCatalog::from_bare_model(&bare, admitted.reference_model(), &mut denied),
            Err(ReferenceCatalogError::Projection(error))
                if error.code == filament_contract_model::ExactTypeProjectionErrorCode::ExhaustedStorage
        ));
        let limit = owner.view().effective_limits().work_units;
        let remaining = limit - owner.consumed(NormalizationLimitKind::WorkUnits);
        owner
            .charge_reference_work(NormalizationChargePoint::ReferenceCatalog, remaining)
            .unwrap();
        assert!(matches!(
            ReferenceCatalog::from_checked_model(checked, system.reference_model(), &mut joins),
            Err(ReferenceCatalogError::Normalization(_))
        ));
        assert_eq!(
            owner.consumed(NormalizationLimitKind::WorkUnits),
            limit,
            "denial never resets or replaces the original meter"
        );
    }

    /// Every reference form a direct call restores against a complete
    /// population: a held object and a well-formed identity the population
    /// does not hold both restore, so the call's own admission refuses the
    /// latter as `DanglingReference { position }` in declared parameter order;
    /// a malformed identity is refused by the reader as an invalid runtime
    /// input naming the identity member.
    #[trace("FR-100-AC-17")]
    #[trace("FR-940-AC-62")]
    #[trace("FSpec-FR-181-AC-21")]
    #[test]
    fn call_restoration_leaves_membership_to_call_admission() {
        use fsl_foundation::diagnostic::Code;
        use serde_json::json;

        let node = json!({
            "package": super::reference_fixture::PACKAGE_IDENTITY,
            "path": ["model", "object_type", "ix://example/config-version/ConfigVersion"],
            "ordinal": 0,
        });
        let wire = |identity: &str| {
            json!({"type": "reference", "universe": node,
                "object_type": {"owner_effective_type": null, "original": {
                    "package": super::reference_fixture::PACKAGE_IDENTITY,
                    "node": "ix://example/config-version/ConfigVersion"}},
                "identity": identity})
        };
        with_carrier_codec(|codec| {
            let cancel = Cancel::new();
            for (form, identity, expected) in [
                ("present", "63617272696572", Ok("carrier")),
                ("well-formed absent", "67686f7374", Ok("ghost")),
                (
                    "malformed",
                    "zz",
                    Err((Code::InvalidRuntimeInput, "invalid-value")),
                ),
            ] {
                let mut budget = Budget::new(16_000_000, 16_000_000);
                let restored = codec.restore_reference(&wire(identity), &mut budget, &cancel, 64);
                match (restored, expected) {
                    (Ok(reference), Ok(object)) => {
                        assert_eq!(reference.object().as_str(), object, "{form}");
                    }
                    (Err(error), Err((code, cause))) => {
                        assert_eq!(
                            crate::reference_codec::refusal::reference_error_code(&error),
                            code,
                            "{form}"
                        );
                        assert_eq!(
                            crate::reference_codec::refusal::reference_error_cause(&error),
                            Some(cause),
                            "{form}"
                        );
                        assert_eq!(
                            crate::reference_codec::refusal::reference_error_pointer(&error),
                            "/identity",
                            "{form}"
                        );
                    }
                    (actual, _) => panic!("{form}: unexpected restoration {actual:?}"),
                }
            }
        });
    }

    #[trace("FR-277-AC-14")]
    #[test]
    fn complete_carrier_bytes_bound_transitions_templates_and_scalar_certificates() {
        use filament_exact::Rational;
        use filament_semantic_value::model_transition::ModelTransition;
        use serde_json::json;

        with_carrier_codec(|codec| {
            let transition = ModelTransition::new(
                r#""tick""#.to_owned(),
                None,
                Vec::new(),
                filament_canonical::Limits::new(100_000),
            )
            .unwrap();
            let template = crate::TaskTransitionTemplate {
                action: crate::TaskTransitionAction::Release,
                task_set: "line\n雪".to_owned(),
                task: "quoted\"task".to_owned(),
                job_rank: 0,
                slot: 0,
                release: transition.clone(),
                source_transition: Some(transition.clone()),
                priority: Some(1),
            };
            let rational = || Rational::from_integer(Integer::one());
            let product = crate::certificate::task_product::closed_no_release_product(vec![
                crate::TaskQueueBound {
                    task_set: template.task_set.clone(),
                    task: template.task.clone(),
                    arrival: crate::TaskArrivalKind::Periodic,
                    interarrival: rational(),
                    relative_deadline: rational(),
                    max_jitter: Rational::from_integer(Integer::zero()),
                    work_lower: rational(),
                    work_upper: rational(),
                    max_jobs: 1,
                },
            ])
            .unwrap();
            let mut certificate = crate::ZoneCertificate {
                obligation: (),
                scale: Integer::one(),
                lu_bounds: crate::LuBounds {
                    lower: Vec::new(),
                    upper: Vec::new(),
                },
                nodes: vec![crate::CertNode {
                    state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(
                        b"null".to_vec(),
                    ),
                    automaton_state: 0,
                    zone: crate::Zone::zero(1),
                    locked: false,
                    product: None,
                }],
                edges: Vec::new(),
                initials: vec![0],
                components: None,
                non_zeno: None,
                divergence: None,
                admitted: None,
                state_graph: None,
                refinement: None,
                task_product: None,
            };
            let identity = json!({"name": "identity\n雪\""});
            let expected =
                crate::certificate::task_product::source_transition_wire(&transition).unwrap();
            assert_complete_carrier_limit(codec, &expected, |scope| {
                scope.encode_transition(&transition)
            });
            assert_complete_carrier_limit(codec, &template.to_wire().unwrap(), |scope| {
                scope.encode_task_template(&template)
            });
            assert_complete_carrier_limit(codec, &product.to_wire().unwrap(), |scope| {
                product
                    .to_wire_with_references(scope)
                    .map_err(|error| match error {
                        crate::TaskProductReferenceError::Reference(error) => error,
                        error => panic!("valid product shape: {error:?}"),
                    })
            });
            assert_complete_carrier_limit(
                codec,
                &certificate.to_wire(identity.clone()).unwrap(),
                |scope| {
                    certificate
                        .to_wire_with_references(identity.clone(), None, scope)
                        .map_err(|error| match error {
                            crate::ZoneCertificateReferenceError::Reference(error) => error,
                            error => panic!("valid scalar certificate: {error:?}"),
                        })
                },
            );
            certificate.task_product = Some(product);
            certificate.edges = vec![crate::CertEdge {
                from: 0,
                to: 0,
                transition: None,
                task_transition: Some(template),
                part: None,
                horizon: None,
                silent: None,
            }];
            assert_complete_carrier_limit(
                codec,
                &certificate.to_wire(identity.clone()).unwrap(),
                |scope| {
                    certificate
                        .to_wire_with_references(identity.clone(), None, scope)
                        .map_err(|error| match error {
                            crate::ZoneCertificateReferenceError::Reference(error) => error,
                            error => panic!("valid nested certificate: {error:?}"),
                        })
                },
            );
        });
    }
}

/// Materialize only bytes from the original sealed native/plain integer writer.
/// The existing reader supplies parsed numeric metadata; no text-number parser
/// runs on this strict route. Arbitrary input uses the legacy reader or original
/// owned-value clone boundary, never this trusted-written mode.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub(crate) fn written_native_json_with_budget(
    bytes: &[u8],
    budget: &mut dyn IntegerDecimalBudget,
    cancel: &Cancel,
) -> Result<Value, ModelKeyError> {
    let admission = Admission::new(budget, cancel, None);
    let result = admission.written_json_value(bytes);
    admission.finish(result)
}

pub(crate) use json::RecordingJsonBuildError;

/// Copy the original JSON result through the admitted representation walker.
#[implements("FR-895-AC-57", "FR-895-AC-58")]
pub(crate) fn clone_recording_json_with_budget(
    value: &Value,
    budget: &mut dyn IntegerDecimalBudget,
    cancel: &Cancel,
) -> Result<Value, ModelKeyError> {
    let admission = Admission::new(budget, cancel, None);
    let result = admission.borrowed_json(value, usize::MAX);
    admission.finish(result)
}

/// Materialize one already-admitted canonical document with privately held
/// original number ownership hints. Hints confer no result/native authority.
#[implements("FR-895-AC-57", "FR-895-AC-58")]
pub(crate) fn materialize_recording_document_with_budget(
    document: &filament_canonical::Document,
    original: &Value,
    budget: &mut dyn IntegerDecimalBudget,
    cancel: &Cancel,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
) -> Result<Value, RecordingJsonBuildError> {
    let admission = Admission::new(budget, cancel, None);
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
pub(crate) fn materialize_recording_document_with_ordinary_items(
    document: &filament_canonical::Document,
    original: &Value,
    budget: &mut dyn IntegerDecimalBudget,
    cancel: &Cancel,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    ordinary_item: &dyn Fn(usize) -> bool,
) -> Result<Value, RecordingJsonBuildError> {
    let admission = Admission::new(budget, cancel, None);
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

#[cfg(test)]
mod ordinary_item_number_tests {
    use filament_contract_model::{NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource};
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval::simulation::model::ReferenceBudget;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};
    use std::cell::Cell;
    use std::sync::{Arc, Mutex};

    const LOCUS: NativeJoinLocus = NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(0),
        form: "mixed_recording_result_read",
    };

    fn original_budget(work: u64, storage: u64) -> ReferenceBudget {
        (
            Arc::new(Mutex::new(fsl_package::NativeJoinBudget::new(
                work, storage,
            ))),
            filament_semantic_value::identity_limits::IdentityLimits {
                input_bytes: 1_000_000,
            },
        )
    }

    fn ordinary(original: &ReferenceBudget, bytes: &[u8], output: &Value) -> Value {
        crate::materialize_recording_read_json_with_ordinary_items(
            original,
            &Cancel::new(),
            bytes,
            1_000_000,
            output,
            &|position| position == 0,
            LOCUS,
        )
        .expect("ordinary scalar leaves retain their original policy")
    }

    #[test]
    #[trace("FR-621-AC-33", "FR-621-AC-35")]
    fn ordinary_item_fraction_and_exponent_follow_the_shared_outcome_reader() {
        use crate::model_check::settle::{Execution, ResultLabel, Truth};
        let record = crate::StateGraphRecord {
            value: crate::TerminalValue::Refuted,
            state_constraint: false,
            label: ResultLabel::Refuted,
            basis: crate::SettlementBasis::DecisiveCounterexample,
            execution: Execution::Completed,
            truth: Truth::Violated,
            method: crate::EXPLICIT_STATE,
            max_depth: None,
            limits: [
                (crate::ModelCheckLimit::MaxStates, 0),
                (crate::ModelCheckLimit::MaxTransitions, 0),
                (crate::ModelCheckLimit::MaxAutomatonStates, 0),
            ],
            limit_reached: None,
            seed: 0,
            witness_samples: 0,
            walks_stopped: 0,
            end: None,
            undefined: None,
        };
        let mut terminal = crate::TerminalRecord::from_value(
            fsl_foundation::RequestIndex::new(0),
            crate::TerminalValue::Refuted,
        );
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: u64::MAX,
                output_bytes: u64::MAX,
            },
        );
        let item =
            crate::OutcomeItem::from_state_graph_using(&mut terminal, &record, &mut output_owner)
                .expect("the test owner admits the ordinary state-graph item");
        let document = crate::OutcomeDocument::settled(crate::Operation::Analyze, None, vec![item])
            .with_empty_analyze_members();
        let original = serde_json::json!({
            "format": crate::OUTCOME_FORMAT,
            "operation": "analyze",
            "last_stage": null,
            "category": document.category().as_str(),
            "items": serde_json::to_value(document.items()).unwrap(),
            "diagnostics": [],
            "artifacts": [],
            "result": null,
            "registry": [],
            "aggregate": {"status": "incomplete", "gaps": []}
        });
        let mut candidate = original.clone();
        candidate["items"][0]["ordinary_detail"] =
            serde_json::from_str(r#"{"ratio":1.25,"small":1e-7}"#).unwrap();
        let bytes = serde_json::to_vec(&candidate).unwrap();
        let shared = crate::read_outcome_document(&bytes)
            .expect("the original ordinary outcome reader admits these exact scalar values");
        let actual = ordinary(&original_budget(1_000_000, 1_000_000), &bytes, &original);
        assert_eq!(actual["items"][0], shared.items()[0]);
        assert_eq!(
            actual["items"][0]["ordinary_detail"],
            candidate["items"][0]["ordinary_detail"]
        );
        assert!(
            matches!(
                crate::materialize_recording_read_json(
                    &original_budget(1_000_000, 1_000_000),
                    &Cancel::new(),
                    &bytes,
                    1_000_000,
                    &original,
                    LOCUS,
                ),
                Err(crate::NativeProtocolPrefixRefusal::NumberHintMismatch { pointer })
                    if pointer == "/items/0/ordinary_detail/ratio"
            ),
            "the existing strict operation keeps its original contract"
        );
    }

    #[test]
    #[trace("FR-621-AC-34", "FR-621-AC-35", "FR-895-AC-58")]
    fn mixed_item_number_policy_uses_original_positions_and_keeps_protected_hints() {
        // This is numeric representation admission, not a constructed native fact.
        let original: Value = serde_json::from_str(
            r#"{"items":[{"request_index":0,"payload":1.25},{"request_index":1,"payload":2.50}]}"#,
        )
        .unwrap();
        let mut candidate = original.clone();
        candidate["items"][0]["ordinary_detail"] =
            serde_json::from_str(r#"{"ratio":1.125,"small":1e-7}"#).unwrap();
        let bytes = serde_json::to_vec(&candidate).unwrap();
        assert_eq!(
            ordinary(&original_budget(1_000_000, 1_000_000), &bytes, &original),
            candidate
        );
        let mut changed = candidate.clone();
        changed["items"][1]["payload"] = serde_json::from_str("2.75").unwrap();
        let mut relabelled = changed.clone();
        relabelled["items"][1]["request_index"] = json!(0);
        relabelled["items"][1]["claimed_kind"] = json!("ordinary");
        let mut reordered = candidate;
        reordered["items"].as_array_mut().unwrap().swap(0, 1);
        for (value, expected) in [
            (changed, "/items/1/payload"),
            (relabelled, "/items/1/payload"),
            (reordered, "/items/1/ordinary_detail/ratio"),
        ] {
            let bytes = serde_json::to_vec(&value).unwrap();
            assert!(
                matches!(
                    crate::materialize_recording_read_json_with_ordinary_items(
                        &original_budget(1_000_000, 1_000_000),
                        &Cancel::new(),
                        &bytes,
                        1_000_000,
                        &original,
                        &|position| position == 0,
                        LOCUS,
                    ),
                    Err(crate::NativeProtocolPrefixRefusal::NumberHintMismatch { pointer })
                        if pointer == expected
                ),
                "candidate labels and array contents never select the ordinary policy"
            );
        }
        let outside = br#"{"extra":1.25,"items":[{"payload":1.25},{"payload":2.50}]}"#;
        assert!(matches!(
            crate::materialize_recording_read_json_with_ordinary_items(
                &original_budget(1_000_000, 1_000_000),
                &Cancel::new(),
                outside,
                1_000_000,
                &original,
                &|_| true,
                LOCUS,
            ),
            Err(crate::NativeProtocolPrefixRefusal::NumberHintMismatch { pointer })
                if pointer == "/extra"
        ));
        let extra = br#"{"items":[{"payload":1.25},{"payload":2.50},{"payload":9.75}]}"#;
        assert!(matches!(
            crate::materialize_recording_read_json_with_ordinary_items(
                &original_budget(1_000_000, 1_000_000),
                &Cancel::new(),
                extra,
                1_000_000,
                &original,
                &|position| position == 0 || position == 2,
                LOCUS,
            ),
            Err(crate::NativeProtocolPrefixRefusal::NumberHintMismatch { pointer })
                if pointer == "/items/2/payload"
        ));
    }

    #[test]
    #[trace("FR-621-AC-35", "FR-895-AC-57", "FR-895-AC-58")]
    fn mixed_item_number_reads_keep_original_admission_and_first_denial() {
        let original = json!({"items":[{},{"payload":2}]});
        let bytes = br#"{"items":[{"ratio":1.25,"small":1e-7},{"payload":2}]}"#;
        let measured = original_budget(1_000_000, 1_000_000);
        ordinary(&measured, bytes, &original);
        let spent = measured.0.lock().unwrap().consumed();
        assert!(spent.work > 0 && spent.storage > 0);
        let exact = original_budget(spent.work, spent.storage);
        ordinary(&exact, bytes, &original);
        assert_eq!(exact.0.lock().unwrap().consumed(), spent);
        for (work, storage, kind) in [
            (spent.work - 1, spent.storage, NativeJoinChargeKind::Work),
            (spent.work, spent.storage - 1, NativeJoinChargeKind::Storage),
        ] {
            let short = original_budget(work, storage);
            let error = crate::materialize_recording_read_json_with_ordinary_items(
                &short,
                &Cancel::new(),
                bytes,
                1_000_000,
                &original,
                &|position| position == 0,
                LOCUS,
            )
            .unwrap_err();
            assert!(matches!(
                error,
                crate::NativeProtocolPrefixRefusal::Budget { denied, .. }
                    if denied.kind == kind
            ));
        }
        let cancel = Cancel::new();
        let calls = Cell::new(0);
        let ordinary_item = |position| {
            calls.set(calls.get() + 1);
            position == 0
        };
        let denied = crate::materialize_recording_read_json_with_ordinary_items(
            &exact,
            &cancel,
            bytes,
            1_000_000,
            &original,
            &ordinary_item,
            LOCUS,
        )
        .unwrap_err();
        assert!(matches!(
            denied,
            crate::NativeProtocolPrefixRefusal::Budget {
                denied: filament_contract_model::NativeJoinDeniedCharge {
                    kind: NativeJoinChargeKind::Work,
                    ..
                },
                ..
            }
        ));
        assert_eq!(
            calls.get(),
            0,
            "no new leaf is inspected after the original allowance"
        );
        cancel.cancel(CancelCause::Deadline);
        let later = crate::materialize_recording_read_json_with_ordinary_items(
            &exact,
            &cancel,
            bytes,
            1_000_000,
            &original,
            &ordinary_item,
            LOCUS,
        )
        .unwrap_err();
        assert_eq!(
            later, denied,
            "later cancellation cannot replace first denial"
        );
        assert_eq!(exact.0.lock().unwrap().consumed(), spent);
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let original_budget = original_budget(1_000_000, 1_000_000);
            let cancel = Cancel::new();
            cancel.cancel(cause);
            let error = crate::materialize_recording_read_json_with_ordinary_items(
                &original_budget,
                &cancel,
                bytes,
                1_000_000,
                &original,
                &ordinary_item,
                LOCUS,
            )
            .unwrap_err();
            assert_eq!(error, crate::NativeProtocolPrefixRefusal::Cancelled(cause));
            assert_eq!(original_budget.0.lock().unwrap().consumed().work, 0);
            assert_eq!(original_budget.0.lock().unwrap().consumed().storage, 0);
        }
    }
}
