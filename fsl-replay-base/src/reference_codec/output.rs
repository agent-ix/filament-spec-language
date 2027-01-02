// SPDX-License-Identifier: AGPL-3.0-or-later
//! Backend conversion at the typed slots of existing analysis carriers.

use super::{ReferenceCodecError, ReferenceFailure, ReferencePurpose, ReferenceScope};
use crate::reference_codec::ReferenceScopeExt as _;
use ix_trace_rs::implements;
use serde_json::Value;
use std::sync::Arc;

/// The original typed refusal of backend carrier cataloging or conversion.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ReferenceOutputError {
    /// The exact package clause form projection retained its owner refusal.
    #[error(transparent)]
    UseForm(Box<fsl_package_read::BareClauseFormRefusal>),
    /// The original invocation ledger cannot be borrowed after poisoning.
    #[error("the original invocation native-join ledger is unavailable")]
    BudgetUnavailable,
    /// Original admitted consuming-use/source reader refusal.
    #[error(transparent)]
    UseSource(#[from] Box<fsl_package_read::occurrence_source::UseSourceRefusal>),
    /// The genuine runtime's structural/native declaration join refused.
    #[error(transparent)]
    Catalog(#[from] fsl_package_read::reference_catalog::ReferenceCatalogError),
    /// The shared typed reference conversion refused.
    #[error(transparent)]
    Codec(#[from] ReferenceCodecError),
    /// The native certificate writer refused its original non-reference shape.
    #[error(transparent)]
    ZoneWire(#[from] ZoneCertificateWireError),
    /// A nested task-product member retained its original native shape refusal.
    #[error(transparent)]
    TaskShape(#[from] crate::task_transition::TaskProductShapeRefusal),
    /// The native task-product writer had no spelling for its value.
    #[error(transparent)]
    TaskWire(#[from] crate::reference_codec::TaskProductWireError),
}

impl ReferenceOutputError {
    /// The shared run boundary's existing code and cause for this refusal.
    #[implements("FR-531-AC-69")]
    #[implements("FR-753-AC-11")]
    #[implements("FR-230-AC-78")]
    pub fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
        if let Self::UseSource(cause) = self {
            return cause.catalog_code();
        }
        let (code, cause) = match self {
            Self::UseSource(_) => unreachable!("handled above"),
            Self::UseForm(cause) => return cause.catalog_code(),
            Self::BudgetUnavailable => (
                fsl_foundation::Code::RuntimeInvariant,
                Some("invocation-ledger-unavailable"),
            ),
            Self::Catalog(cause) => (
                super::refusal::catalog_error_code(cause),
                super::refusal::catalog_error_cause(cause),
            ),
            Self::Codec(cause) => (
                super::refusal::reference_error_code(cause),
                super::refusal::reference_error_cause(cause),
            ),
            Self::ZoneWire(ZoneCertificateWireError::ClockLayout { source, .. }) => {
                match source.as_ref() {
                    fsl_eval::simulation::model::ModelRestoreError::Key(
                        fsl_eval::simulation::model::ModelKeyError::Stopped(stop),
                    ) if fsl_foundation::stop_record::is_interruption(stop) => {
                        (crate::shared_wire::diagnostic::stop_catalog(stop).0, None)
                    }
                    _ => (
                        fsl_foundation::Code::ResourceExhausted,
                        Some("insufficient-next-charge"),
                    ),
                }
            }
            Self::ZoneWire(_) | Self::TaskShape(_) | Self::TaskWire(_) => (
                fsl_foundation::Code::InvalidRuntimeInput,
                Some("invalid-value"),
            ),
        };
        filament_semantic_value::catalog::CatalogCode::new(code.as_str(), cause.unwrap_or(""))
    }

    /// The shared codec's full member pointer, empty for catalog admission.
    #[implements("FR-531-AC-69")]
    #[implements("FR-230-AC-78")]
    pub fn pointer(&self) -> &str {
        match self {
            Self::Catalog(_) | Self::BudgetUnavailable => "",
            Self::UseForm(_) => "/checked_term_data/use_locations",
            Self::UseSource(_) => "/checked_term_data/use_locations",
            Self::Codec(cause) => super::refusal::reference_error_pointer(cause),
            Self::ZoneWire(ZoneCertificateWireError::Shape(cause)) | Self::TaskShape(cause) => {
                &cause.pointer
            }
            Self::ZoneWire(ZoneCertificateWireError::ClockLayout { pointer, .. }) => pointer,
            Self::ZoneWire(_) | Self::TaskWire(_) => "",
        }
    }

    /// The original caller cancellation, without replacement or display parsing.
    #[implements("FR-531-AC-69")]
    #[implements("FR-230-AC-78")]
    pub fn cancellation(&self) -> Option<filament_exact::CancelCause> {
        let kernel = match self {
            Self::Catalog(fsl_package_read::reference_catalog::ReferenceCatalogError::Denied(
                stop,
            )) => Some(stop),
            Self::Codec(cause) => super::refusal::reference_kernel_stop(cause),
            _ => None,
        };
        if let Some(filament_exact::Stop::Cancelled { cause }) = kernel {
            return Some(*cause);
        }
        match self.stop()? {
            record if record.cause == fsl_foundation::stop_record::StopCause::Cancelled => {
                Some(filament_exact::CancelCause::Requested)
            }
            record if record.cause == fsl_foundation::stop_record::StopCause::Deadline => {
                Some(filament_exact::CancelCause::Deadline)
            }
            _ => None,
        }
    }

    /// Borrow the stop record FSL holds for an admitted identity conversion.
    #[doc(hidden)]
    pub fn stop(&self) -> Option<&fsl_foundation::stop_record::StopRecord> {
        match self {
            Self::Codec(cause) => super::refusal::reference_stop(cause),
            Self::ZoneWire(ZoneCertificateWireError::ClockLayout { source, .. }) => {
                match source.as_ref() {
                    fsl_eval::simulation::model::ModelRestoreError::Key(
                        fsl_eval::simulation::model::ModelKeyError::Stopped(stop),
                    ) => Some(stop),
                    _ => None,
                }
            }
            Self::Catalog(_)
            | Self::UseSource(_)
            | Self::UseForm(_)
            | Self::BudgetUnavailable
            | Self::ZoneWire(_)
            | Self::TaskShape(_)
            | Self::TaskWire(_) => None,
        }
    }
}

impl From<ZoneCertificateReferenceError> for ReferenceOutputError {
    fn from(cause: ZoneCertificateReferenceError) -> Self {
        match cause {
            ZoneCertificateReferenceError::Reference(cause) => Self::Codec(cause),
            ZoneCertificateReferenceError::Wire(cause) => Self::ZoneWire(cause),
            ZoneCertificateReferenceError::TaskProduct(cause) => match cause {
                TaskProductReferenceError::Reference(cause) => Self::Codec(cause),
                TaskProductReferenceError::Shape(cause) => Self::TaskShape(cause),
                TaskProductReferenceError::Wire(cause) => Self::TaskWire(cause),
            },
        }
    }
}

/// Run an output writer against the actual runtime's retained owners and the
/// original invocation ledger. Native callers without backend policy yield no
/// context; no new allowance or normalization is created.
///
/// # Errors
/// The original catalog admission or runtime-authentication refusal.
#[implements("FR-940-AC-61", "FR-277-AC-14", "FR-628-AC-4")]
pub fn with_model_output_context<T>(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    action: impl FnOnce(&mut ReferenceScope<'_, '_, '_, '_>) -> T,
) -> Result<Option<T>, ReferenceOutputError> {
    let Some((_, identity)) = system.input().reference_budget() else {
        return Ok(None);
    };
    let catalog = {
        let model = system.reference_model();
        if let Some(source) = system.input().reference_source_owner() {
            fsl_package_read::reference_catalog::ReferenceCatalog::from_checked_model(
                source, model, bounds, storage,
            )?
        } else {
            let owner =
                system
                    .input()
                    .package_owner()
                    .ok_or_else(|| ReferenceCodecError::Refused {
                        reason: ReferenceFailure::ForeignCatalog,
                        pointer: String::new(),
                    })?;
            fsl_package_read::reference_catalog::ReferenceCatalog::from_bare_model(
                owner.package(),
                model,
                bounds,
                storage,
            )?
        }
    };
    let codec = super::ReferenceCodec::new(&catalog, system)?;
    let resources = crate::reference_budget::ReferenceResources::new(bounds, storage);
    let mut scope = codec.scope(
        resources,
        usize::MAX,
        filament_canonical::Limits::new(identity.input_bytes),
    );
    Ok(Some(action(&mut scope)))
}

/// An already converted carrier retained after its runtime has finished.
/// Cloning shares the same value; final disposal uses the shared iterative
/// JSON teardown rather than recursively dropping an accepted deep value.
#[derive(Clone)]
pub struct ReferenceOutput(Arc<super::json::DeepJson>);

impl ReferenceOutput {
    /// Borrow the completed carrier without copying its reference identities.
    pub fn form(&self) -> &Value {
        self.0
             .0
            .as_ref()
            .expect("a retained completed reference carrier")
    }
}

impl std::fmt::Debug for ReferenceOutput {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self.form(), formatter)
    }
}

impl PartialEq for ReferenceOutput {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || self.form() == other.form()
    }
}

impl Eq for ReferenceOutput {}

impl serde::Serialize for ReferenceOutput {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde::Serialize::serialize(self.form(), serializer)
    }
}

/// The existing writer that produced a carrier's typed reference slots.
/// Native wire values have hexadecimal identities; native values retain text.
/// The choice comes from the writer, never from an identity's spelling.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReferenceOutputKind {
    /// A native typed value before FR-267 identity spelling.
    NativeValue,
    /// A native typed value after FR-267 identity spelling.
    NativeWireValue,
    /// An already converted backend typed value, checked without restoration.
    BackendValue,
    /// An FR-181 transition, including derived task transitions and stutters.
    Transition,
    /// An FR-364 model trace written by the outcome counterexample writer.
    Temporal,
    /// Concrete refinement trace slots, excluding its abstract failure guard.
    RefinementTrace,
    /// The abstract transition named by a refinement failure.
    RefinementFailure,
    /// An FR-393 state-graph evidence arm.
    GraphEvidence,
    /// An FR-393 single or tuple instance binding.
    Instance,
    /// An FR-410 sampled witness written by `SampledSpelling`.
    SampledWitness,
    /// The complete FR-410 statistical verdict, with native-wire bindings
    /// and witnesses produced by its one existing outcome writer.
    StatisticalVerdict,
    /// An FR-413 probabilistic witness written by `ProbabilisticValueSchema`.
    ProbabilisticWitness,
    /// The complete native proof basis, including exact entry bindings.
    ProofBasis,
    /// A simulation trace before typed transition spelling; state keys stay opaque.
    SimulationTrace,
    /// A completed simulation item whose traces are already converted, with
    /// native-wire references in its invariant findings.
    Simulation,
    /// Task-search frontier edges; state keys and zones stay opaque.
    TaskSearch,
    /// The request-indexed task-product counterexample entry.
    TaskCounterexample,
    /// One FR-400 trace, selected by its actual model alias.
    HyperTrace,
    /// An undefined evaluation whose guard belongs to the selected runtime.
    Undefined,
    /// An FR-331 terminal cause containing a model transition identity.
    Cause,
}

/// A task-product carrier failure retaining its reference/resource cause.
#[derive(Debug, thiserror::Error)]
pub enum TaskProductReferenceError {
    /// Closed certificate metadata was refused.
    #[error(transparent)]
    Shape(#[from] crate::task_transition::TaskProductShapeRefusal),
    /// The native certificate has no wire spelling.
    #[error(transparent)]
    Wire(#[from] crate::reference_codec::TaskProductWireError),
    /// Canonical conversion stopped under the original caller's resources.
    #[error(transparent)]
    Reference(#[from] ReferenceCodecError),
}

/// Why a certificate has no wire, or a wire no certificate.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ZoneCertificateWireError {
    /// Recovering a node's physical clock layout exhausted its caller's resources.
    #[error("clock layout at {pointer}: {source}")]
    ClockLayout {
        /// The node's original state member.
        pointer: String,
        /// The original key, cancellation or accounting failure.
        source: Box<fsl_eval::simulation::model::ModelRestoreError>,
    },
    /// The certificate carries a member the task-product wire does not.
    #[error("the certificate carries a member outside the task-product form: {0}")]
    Unsupported(&'static str),
    /// A value has no wire spelling.
    #[error("a value has no wire spelling")]
    Unspelled,
    /// A source/template arm requires the original reference context.
    #[error(transparent)]
    Transition(#[from] crate::reference_codec::TaskProductWireError),
    /// The wire is not a task-product `ZoneCertificate`.
    #[error("{}: {:?}", .0.pointer, .0.reason)]
    Shape(crate::task_transition::TaskProductShapeRefusal),
}

impl From<crate::task_transition::TaskProductShapeRefusal> for ZoneCertificateWireError {
    fn from(refusal: crate::task_transition::TaskProductShapeRefusal) -> Self {
        Self::Shape(refusal)
    }
}

/// A certificate refusal retaining the canonical codec's original typed cause.
#[derive(Debug, thiserror::Error)]
pub enum ZoneCertificateReferenceError {
    /// A nested task-product member was refused without erasing its cause.
    #[error(transparent)]
    TaskProduct(#[from] TaskProductReferenceError),
    /// The certificate's shape or non-reference metadata was refused.
    #[error(transparent)]
    Wire(#[from] ZoneCertificateWireError),
    /// Reference conversion stopped, including resource or cancellation denial.
    #[error(transparent)]
    Reference(#[from] ReferenceCodecError),
}

impl From<crate::task_transition::TaskProductShapeRefusal> for ZoneCertificateReferenceError {
    fn from(value: crate::task_transition::TaskProductShapeRefusal) -> Self {
        Self::Wire(value.into())
    }
}

impl ReferenceScope<'_, '_, '_, '_> {
    /// Convert a nested carrier at its known schema pointer. The enclosing
    /// writer performs the one complete-carrier byte check after every
    /// component has used its actual runtime's context.
    ///
    /// # Errors
    /// Original shared conversion causes rooted at `pointer`.
    #[implements("FR-940-AC-61", "FR-277-AC-14")]
    pub fn convert_output_at(
        &mut self,
        value: &Value,
        kind: ReferenceOutputKind,
        pointer: &str,
    ) -> Result<Value, ReferenceCodecError> {
        self.resource_at(pointer, |scope| {
            let mut written = scope.resource_json(value)?;
            scope.output_in(&mut written, kind)?;
            Ok(written)
        })
    }

    /// Convert an owned nested carrier at its known schema pointer. Its
    /// enclosing writer still admits the complete carrier's bytes.
    ///
    /// # Errors
    /// The original admission and conversion causes rooted at `pointer`.
    #[implements("FR-940-AC-61", "FR-277-AC-14")]
    pub fn convert_owned_output_at(
        &mut self,
        value: Value,
        kind: ReferenceOutputKind,
        pointer: &str,
    ) -> Result<Value, ReferenceCodecError> {
        let value = super::json::DeepJson(Some(value));
        self.resource_at(pointer, |scope| scope.output_owned(value, kind))
    }

    /// Retain a carrier whose typed slots were already converted by their
    /// respective runtime contexts. This performs no reference lookup, so a
    /// multi-model tuple does not select one model as another's authority.
    ///
    /// # Errors
    /// Original caller bounds, storage, cancellation and complete byte refusals.
    #[implements("FR-277-AC-14")]
    pub fn retain_completed_output(
        &mut self,
        value: &Value,
    ) -> Result<ReferenceOutput, ReferenceCodecError> {
        let value = self.carrier(|scope| scope.resource_json(value))?;
        self.retain_value(value)
    }
    /// Convert and retain an analysis carrier under this original scope.
    ///
    /// # Errors
    /// The same typed causes and pointers as [`Self::encode_output`].
    #[implements("FR-940-AC-61", "FR-277-AC-14")]
    pub fn retain_output(
        &mut self,
        value: &Value,
        kind: ReferenceOutputKind,
    ) -> Result<ReferenceOutput, ReferenceCodecError> {
        let value = self.encode_output(value, kind)?;
        self.retain_value(value)
    }

    /// Encode and retain a native transition while its runtime is live.
    ///
    /// # Errors
    /// The original shared transition conversion and caller resource refusal.
    #[implements("FR-940-AC-61", "FR-277-AC-14")]
    pub fn retain_transition(
        &mut self,
        transition: &filament_semantic_value::model_transition::ModelTransition,
    ) -> Result<ReferenceOutput, ReferenceCodecError> {
        let value = self.encode_transition(transition)?;
        self.retain_value(value)
    }

    pub(crate) fn retain_value(
        &mut self,
        value: Value,
    ) -> Result<ReferenceOutput, ReferenceCodecError> {
        let value = super::json::DeepJson(Some(value));
        let bytes = std::mem::size_of::<super::json::DeepJson>()
            .checked_add(2 * std::mem::size_of::<usize>())
            .ok_or_else(|| self.resource_overflow())?;
        self.resource_work(bytes)?;
        Ok(ReferenceOutput(Arc::new(value)))
    }
    /// Convert only the declared typed slots of an existing analysis carrier.
    /// User JSON and opaque state/certificate bytes are never searched.
    /// The complete returned carrier has one outer canonical byte check.
    ///
    /// # Errors
    /// Preserves the shared codec's declaration, universe, resource and
    /// cancellation causes and the full pointer of the offending slot.
    #[implements("FR-940-AC-61", "FR-277-AC-14")]
    pub fn encode_output(
        &mut self,
        value: &Value,
        kind: ReferenceOutputKind,
    ) -> Result<Value, ReferenceCodecError> {
        self.carrier(|scope| {
            let mut written = scope.resource_json(value)?;
            scope.output_in(&mut written, kind)?;
            Ok(written)
        })
    }

    /// Convert the typed slots of an owned carrier and admit its complete
    /// canonical bytes under the same limits as the borrowed writer.
    ///
    /// # Errors
    /// The same typed admission and conversion failures as `encode_output`.
    #[implements("FR-940-AC-61", "FR-277-AC-14")]
    pub fn encode_owned_output(
        &mut self,
        value: Value,
        kind: ReferenceOutputKind,
    ) -> Result<Value, ReferenceCodecError> {
        let value = super::json::DeepJson(Some(value));
        self.carrier(|scope| scope.output_owned(value, kind))
    }

    fn output_owned(
        &mut self,
        mut value: super::json::DeepJson,
        kind: ReferenceOutputKind,
    ) -> Result<Value, ReferenceCodecError> {
        let owned = value.0.as_mut().expect("an owned carrier");
        self.scope.admit_owned_json(owned)?;
        self.output_in(owned, kind)?;
        Ok(value.0.take().expect("a converted owned carrier"))
    }

    fn output_in(
        &mut self,
        value: &mut Value,
        kind: ReferenceOutputKind,
    ) -> Result<(), ReferenceCodecError> {
        use ReferenceOutputKind as Kind;
        match kind {
            Kind::NativeValue | Kind::NativeWireValue | Kind::BackendValue => {
                let purpose = match kind {
                    Kind::NativeValue => ReferencePurpose::Encode,
                    Kind::NativeWireValue => ReferencePurpose::EncodeWire,
                    Kind::BackendValue => ReferencePurpose::InspectBackend,
                    _ => unreachable!("typed value kind selected above"),
                };
                *value = self.codec.value_for(value, purpose, 0, &mut self.scope)?;
            }
            Kind::Transition => self.output_transition(value)?,
            Kind::SimulationTrace => self.output_steps(value, "steps", false)?,
            Kind::TaskCounterexample => {
                self.output_member(value, "counterexample", Kind::Temporal)?
            }
            Kind::Simulation => {
                if let Some(findings) = value.get_mut("findings").and_then(Value::as_array_mut) {
                    self.resource_member("findings", |scope| {
                        scope.output_each(findings, |scope, finding| {
                            scope.output_member(finding, "self", Kind::NativeWireValue)
                        })
                    })?;
                }
            }
            Kind::TaskSearch => {
                if let Some(edges) = value.get_mut("edges").and_then(Value::as_array_mut) {
                    self.resource_member("edges", |scope| {
                        scope.output_each(edges, |scope, edge| {
                            scope.output_member(edge, "transition", Kind::Transition)
                        })
                    })?;
                }
            }
            Kind::ProofBasis => {
                if let Some(entries) = value.get_mut("entries").and_then(Value::as_array_mut) {
                    self.resource_member("entries", |scope| {
                        scope.output_each(entries, |scope, entry| {
                            scope.output_member(entry, "binding", Kind::NativeWireValue)?;
                            scope.output_member(entry, "instance", Kind::NativeWireValue)
                        })
                    })?;
                }
            }
            Kind::Instance => match value {
                Value::Array(bindings) => self.output_array(bindings, Kind::Instance)?,
                Value::Object(_) => self.output_member(value, "key", Kind::NativeWireValue)?,
                Value::Null => {}
                _ => return Err(self.scope.fail(ReferenceFailure::MalformedWire)),
            },
            Kind::Temporal | Kind::RefinementTrace => {
                self.output_member(value, "over_binding", Kind::NativeWireValue)?;
                for name in ["prefix", "loop"] {
                    self.output_steps(value, name, false)?;
                }
                if let Some(kind) = value.get_mut("kind").filter(|kind| kind.is_object()) {
                    self.resource_member("kind", |scope| scope.output_undefined(kind))?;
                }
                if let Some(failure) = value
                    .get_mut("refinement_failure")
                    .filter(|_| kind == Kind::Temporal)
                {
                    self.resource_member("refinement_failure", |scope| {
                        scope.output_member(failure, "transition", Kind::Transition)
                    })?;
                }
            }
            Kind::RefinementFailure => self.output_member(value, "transition", Kind::Transition)?,
            Kind::GraphEvidence => {
                if let Value::Array(arms) = value {
                    return self.output_array(arms, Kind::GraphEvidence);
                }
                self.output_member(value, "instance", Kind::Instance)?;
                for name in ["paths", "sampled"] {
                    if let Some(paths) = value.get_mut(name).and_then(Value::as_array_mut) {
                        self.resource_member(name, |scope| {
                            scope.output_each(paths, |scope, witness| {
                                if let Some(path) = witness.get_mut("path") {
                                    scope.resource_member("path", |scope| {
                                        scope.output_steps(path, "steps", false)
                                    })?;
                                }
                                Ok(())
                            })
                        })?;
                    }
                }
                if let Some(stem) = value.get_mut("stem") {
                    self.resource_member("stem", |scope| scope.output_steps(stem, "steps", false))?;
                }
                for name in ["first", "second"] {
                    self.output_steps(value, name, false)?;
                }
                if let Some(undefined) = value.get_mut("undefined") {
                    self.resource_member("undefined", |scope| scope.output_undefined(undefined))?;
                }
            }
            Kind::SampledWitness => {
                self.output_steps(value, "steps", true)?;
                if let Some(end) = value.get_mut("end") {
                    self.resource_member("end", |scope| {
                        if let Some(step) = end.get_mut("step") {
                            scope
                                .resource_member("step", |scope| scope.output_sampled_step(step))?;
                        }
                        Ok(())
                    })?;
                }
            }
            Kind::StatisticalVerdict => {
                if let Some(tests) = value
                    .get_mut("provenance")
                    .and_then(|value| value.get_mut("tests"))
                    .and_then(Value::as_array_mut)
                {
                    self.resource_member("provenance", |scope| {
                        scope.resource_member("tests", |scope| {
                            scope.output_each(tests, |scope, test| {
                                scope.output_member(test, "binding", Kind::NativeWireValue)
                            })
                        })
                    })?;
                }
                if let Some(witnesses) = value.get_mut("witnesses").and_then(Value::as_array_mut) {
                    self.resource_member("witnesses", |scope| {
                        scope.output_array(witnesses, Kind::SampledWitness)
                    })?;
                }
            }
            Kind::ProbabilisticWitness => self.output_probability(value)?,
            Kind::HyperTrace => self.output_steps(value, "steps", false)?,
            Kind::Undefined => self.output_undefined(value)?,
            Kind::Cause => {
                self.output_member(value, "transition", Kind::Transition)?;
                self.output_member(value, "identity", Kind::Transition)?;
            }
        }
        Ok(())
    }

    fn output_member(
        &mut self,
        value: &mut Value,
        name: &str,
        kind: ReferenceOutputKind,
    ) -> Result<(), ReferenceCodecError> {
        if let Some(member) = value.get_mut(name).filter(|member| !member.is_null()) {
            self.resource_member(name, |scope| scope.output_in(member, kind))?;
        }
        Ok(())
    }

    fn output_each(
        &mut self,
        values: &mut [Value],
        mut action: impl FnMut(&mut Self, &mut Value) -> Result<(), ReferenceCodecError>,
    ) -> Result<(), ReferenceCodecError> {
        for (index, value) in values.iter_mut().enumerate() {
            self.resource_work(1)?;
            self.resource_work(20)?;
            let index = index.to_string();
            self.resource_member(&index, |scope| action(scope, value))?;
        }
        Ok(())
    }

    fn output_array(
        &mut self,
        values: &mut [Value],
        kind: ReferenceOutputKind,
    ) -> Result<(), ReferenceCodecError> {
        self.output_each(values, |scope, value| scope.output_in(value, kind))
    }

    fn output_transition(&mut self, value: &mut Value) -> Result<(), ReferenceCodecError> {
        use ReferenceOutputKind as Kind;
        if let Some(parts) = value.as_array() {
            let marker = parts.first().and_then(Value::as_str);
            return match (marker, parts.len()) {
                (Some("post-state"), 2)
                | (
                    Some(
                        "terminal-stutter" | "delay" | "enter-idle-delay" | "enter-idle-tail"
                        | "idle-delay" | "idle-observe",
                    ),
                    1,
                ) => Ok(()),
                _ => Err(self.scope.fail(ReferenceFailure::MalformedWire)),
            };
        }
        match value.get("type").and_then(Value::as_str) {
            Some("transition") => {
                self.scope
                    .closed(value, &["type", "operation", "receiver", "arguments"])?;
                self.output_member(value, "receiver", Kind::NativeWireValue)?;
                self.resource_member("arguments", |scope| {
                    let arguments = value
                        .get_mut("arguments")
                        .and_then(Value::as_array_mut)
                        .ok_or_else(|| scope.scope.fail(ReferenceFailure::MalformedWire))?;
                    scope.output_array(arguments, Kind::NativeWireValue)
                })?;
            }
            Some("task-transition") => {
                self.output_member(value, "release", Kind::Transition)?;
                self.output_member(value, "source_transition", Kind::Transition)?;
            }
            // These existing alphabet markers carry no typed value slots.
            Some(
                "terminal-stutter" | "closure-stutter" | "stutter" | "delay" | "time-pass"
                | "post-state" | "enter-idle-delay" | "idle-delay" | "idle-observe",
            ) => {}
            _ => return Err(self.scope.fail(ReferenceFailure::MalformedWire)),
        }
        Ok(())
    }

    fn output_steps(
        &mut self,
        value: &mut Value,
        name: &str,
        sampled: bool,
    ) -> Result<(), ReferenceCodecError> {
        if let Some(steps) = value.get_mut(name).and_then(Value::as_array_mut) {
            self.resource_member(name, |scope| {
                scope.output_each(steps, |scope, step| {
                    if sampled {
                        scope.output_sampled_step(step)
                    } else {
                        scope.output_member(step, "transition", ReferenceOutputKind::Transition)
                    }
                })
            })?;
        }
        Ok(())
    }

    fn output_undefined(&mut self, value: &mut Value) -> Result<(), ReferenceCodecError> {
        if let Some(at) = value.get_mut("where") {
            self.resource_member("where", |scope| {
                scope.output_member(at, "transition", ReferenceOutputKind::Transition)
            })?;
        }
        Ok(())
    }

    fn output_sampled_step(&mut self, value: &mut Value) -> Result<(), ReferenceCodecError> {
        use ReferenceOutputKind as Kind;
        self.output_member(value, "transition", Kind::Transition)?;
        self.output_member(value, "scheduled", Kind::Transition)?;
        if let Some(random) = value.get_mut("random").and_then(Value::as_array_mut) {
            self.resource_member("random", |scope| {
                scope.output_array(random, Kind::NativeWireValue)
            })?;
        }
        if let Some(draws) = value.get_mut("draws").and_then(Value::as_array_mut) {
            self.resource_member("draws", |scope| {
                scope.output_each(draws, |scope, draw| {
                    if let Some(delay) = draw.get_mut("delay") {
                        scope.resource_member("delay", |scope| {
                            scope.output_member(delay, "identity", Kind::Transition)
                        })?;
                    }
                    Ok(())
                })
            })?;
        }
        if let Some(rewards) = value.get_mut("rewards").and_then(Value::as_array_mut) {
            self.resource_member("rewards", |scope| {
                scope.output_each(rewards, |scope, reward| {
                    scope.output_member(reward, "value", Kind::NativeWireValue)
                })
            })?;
        }
        Ok(())
    }

    fn output_probability(&mut self, value: &mut Value) -> Result<(), ReferenceCodecError> {
        use ReferenceOutputKind as Kind;
        self.output_member(value, "binding", Kind::NativeWireValue)?;
        self.output_member(value, "instance", Kind::NativeWireValue)?;
        if let Some(paths) = value
            .get_mut("evidence")
            .and_then(|value| value.get_mut("paths"))
            .and_then(Value::as_array_mut)
        {
            self.resource_member("evidence", |scope| {
                scope.resource_member("paths", |scope| {
                    scope.output_each(paths, |scope, path| {
                        let steps = path
                            .as_array_mut()
                            .ok_or_else(|| scope.scope.fail(ReferenceFailure::MalformedWire))?;
                        scope.output_each(steps, |scope, step| {
                            scope.output_member(step, "transition", Kind::Transition)?;
                            if let Some(random) =
                                step.get_mut("random").and_then(Value::as_array_mut)
                            {
                                scope.resource_member("random", |scope| {
                                    scope.output_array(random, Kind::NativeValue)
                                })?;
                            }
                            Ok(())
                        })
                    })
                })
            })?;
        }
        if let Some(evidence) = value.get_mut("evidence") {
            self.resource_member("evidence", |scope| {
                if let Some(path) = evidence.get_mut("path").and_then(Value::as_array_mut) {
                    scope.resource_member("path", |scope| scope.output_probability_steps(path))?;
                }
                if let Some(undefined) = evidence.get_mut("undefined") {
                    scope
                        .resource_member("undefined", |scope| scope.output_undefined(undefined))?;
                }
                Ok(())
            })?;
        }
        if let Some(entries) = value
            .get_mut("scheduler")
            .and_then(|value| value.get_mut("entries"))
            .and_then(Value::as_array_mut)
        {
            self.resource_member("scheduler", |scope| {
                scope.resource_member("entries", |scope| {
                    scope.output_each(entries, |scope, entry| {
                        if let Some(choice) = entry.get_mut("choice") {
                            scope.resource_member("choice", |scope| {
                                if choice.get("type").and_then(Value::as_str) == Some("randomized")
                                {
                                    if let Some(alternatives) =
                                        choice.get_mut("choices").and_then(Value::as_array_mut)
                                    {
                                        scope.resource_member("choices", |scope| {
                                            scope.output_each(alternatives, |scope, alternative| {
                                                scope.output_member(
                                                    alternative,
                                                    "choice",
                                                    Kind::Transition,
                                                )
                                            })
                                        })?;
                                    }
                                    Ok(())
                                } else {
                                    scope.output_transition(choice)
                                }
                            })?;
                        }
                        Ok(())
                    })
                })
            })?;
        }
        if let Some(undefined) = value.get_mut("undefined") {
            self.resource_member("undefined", |scope| scope.output_undefined(undefined))?;
        }
        Ok(())
    }

    fn output_probability_steps(&mut self, steps: &mut [Value]) -> Result<(), ReferenceCodecError> {
        self.output_each(steps, |scope, step| {
            scope.output_member(step, "transition", ReferenceOutputKind::Transition)?;
            if let Some(random) = step.get_mut("random").and_then(Value::as_array_mut) {
                scope.resource_member("random", |scope| {
                    scope.output_array(random, ReferenceOutputKind::NativeValue)
                })?;
            }
            Ok(())
        })
    }
}
