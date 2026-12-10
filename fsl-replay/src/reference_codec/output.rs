// SPDX-License-Identifier: AGPL-3.0-or-later
//! Backend conversion at the typed slots of existing analysis carriers.

use super::{ReferenceCodecError, ReferenceFailure, ReferencePurpose, ReferenceScope};
use ix_trace_rs::implements;
use serde_json::Value;
use std::sync::Arc;

/// The original typed refusal of backend carrier cataloging or conversion.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ReferenceOutputError {
    /// The exact package clause form projection retained its owner refusal.
    #[error(transparent)]
    UseForm(Box<fsl_package::BareClauseFormRefusal>),
    /// The original invocation ledger cannot be borrowed after poisoning.
    #[error("the original invocation native-join ledger is unavailable")]
    BudgetUnavailable,
    /// Original admitted consuming-use/source reader refusal.
    #[error(transparent)]
    UseSource(#[from] Box<fsl_package::occurrence_source::UseSourceRefusal>),
    /// The genuine runtime's structural/native declaration join refused.
    #[error(transparent)]
    Catalog(#[from] fsl_package::ReferenceCatalogError),
    /// The shared typed reference conversion refused.
    #[error(transparent)]
    Codec(#[from] ReferenceCodecError),
    /// The native certificate writer refused its original non-reference shape.
    #[error(transparent)]
    ZoneWire(#[from] crate::ZoneCertificateWireError),
    /// A nested task-product member retained its original native shape refusal.
    #[error(transparent)]
    TaskShape(#[from] crate::TaskProductShapeRefusal),
    /// The native task-product writer had no spelling for its value.
    #[error(transparent)]
    TaskWire(#[from] crate::TaskProductWireError),
}

impl ReferenceOutputError {
    /// The shared run boundary's existing code and cause for this refusal.
    #[implements("FR-531-AC-69")]
    pub fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
        if let Self::UseSource(cause) = self {
            return cause.catalog_code();
        }
        let (code, cause) = match self {
            Self::UseSource(_) => unreachable!("handled above"),
            Self::UseForm(cause) => {
                use fsl_package::BareClauseFormRefusal as Form;
                match cause.as_ref() {
                    Form::Use(error) => return error.catalog_code(),
                    Form::Native(error) => {
                        return fsl_package::occurrence_source::UseSourceRefusal::Native(*error)
                            .catalog_code()
                    }
                    Form::Allocation(_) | Form::NativeAllocation { .. } => (
                        fsl_foundation::Code::ResourceExhausted,
                        Some("allocation-failed"),
                    ),
                    Form::Form(_) | Form::View(_) => {
                        (fsl_foundation::Code::InvalidPackage, Some("invalid-value"))
                    }
                }
            }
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
            Self::ZoneWire(_) | Self::TaskShape(_) | Self::TaskWire(_) => (
                fsl_foundation::Code::InvalidRuntimeInput,
                Some("invalid-value"),
            ),
        };
        filament_semantic_value::catalog::CatalogCode::new(code.as_str(), cause.unwrap_or(""))
    }

    /// The shared codec's full member pointer, empty for catalog admission.
    #[implements("FR-531-AC-69")]
    pub fn pointer(&self) -> &str {
        match self {
            Self::Catalog(_) | Self::BudgetUnavailable => "",
            Self::UseForm(_) => "/checked_term_data/use_locations",
            Self::UseSource(_) => "/checked_term_data/use_locations",
            Self::Codec(cause) => super::refusal::reference_error_pointer(cause),
            Self::ZoneWire(crate::ZoneCertificateWireError::Shape(cause))
            | Self::TaskShape(cause) => &cause.pointer,
            Self::ZoneWire(_) | Self::TaskWire(_) => "",
        }
    }

    /// The original caller cancellation, without replacement or display parsing.
    #[implements("FR-531-AC-69")]
    pub fn cancellation(&self) -> Option<filament_exact::CancelCause> {
        match self {
            Self::Catalog(_) | Self::UseSource(_) | Self::UseForm(_) | Self::BudgetUnavailable => {
                None
            }
            Self::Codec(cause) => super::refusal::reference_cancel_cause(cause),
            Self::ZoneWire(_) | Self::TaskShape(_) | Self::TaskWire(_) => None,
        }
    }
}

impl From<crate::ZoneCertificateReferenceError> for ReferenceOutputError {
    fn from(cause: crate::ZoneCertificateReferenceError) -> Self {
        match cause {
            crate::ZoneCertificateReferenceError::Reference(cause) => Self::Codec(cause),
            crate::ZoneCertificateReferenceError::Wire(cause) => Self::ZoneWire(cause),
            crate::ZoneCertificateReferenceError::TaskProduct(cause) => match cause {
                crate::TaskProductReferenceError::Reference(cause) => Self::Codec(cause),
                crate::TaskProductReferenceError::Shape(cause) => Self::TaskShape(cause),
                crate::TaskProductReferenceError::Wire(cause) => Self::TaskWire(cause),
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
    cancel: &filament_exact::Cancel,
    action: impl FnOnce(&mut ReferenceScope<'_, '_, '_, '_>) -> T,
) -> Result<Option<T>, ReferenceOutputError> {
    let Some((budget, identity)) = system.input().reference_budget() else {
        return Ok(None);
    };
    // Admission is one native phase. Do not hold its lock while a codec or
    // a caller callback is running under the retained normalization owners.
    let catalog = {
        let mut budget = budget
            .lock()
            .map_err(|_| ReferenceOutputError::BudgetUnavailable)?;
        let model = system.reference_model();
        if let Some(source) = system.input().reference_source_owner() {
            fsl_package::ReferenceCatalog::from_checked_model(source, model, &mut budget)?
        } else {
            let owner =
                system
                    .input()
                    .package_owner()
                    .ok_or_else(|| ReferenceCodecError::Refused {
                        reason: ReferenceFailure::ForeignCatalog,
                        pointer: String::new(),
                    })?;
            fsl_package::ReferenceCatalog::from_bare_model(owner.package(), model, &mut budget)?
        }
    };
    let codec = super::ReferenceCodec::new(&catalog, system)?;
    let mut budget = crate::NormalizationReferenceBudget::snapshot(&catalog);
    let mut scope = codec.scope(
        &mut budget,
        cancel,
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
    Shape(#[from] crate::TaskProductShapeRefusal),
    /// The native certificate has no wire spelling.
    #[error(transparent)]
    Wire(#[from] crate::TaskProductWireError),
    /// Canonical conversion stopped under the original caller's resources.
    #[error(transparent)]
    Reference(#[from] ReferenceCodecError),
}

/// Why a certificate has no wire, or a wire no certificate.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ZoneCertificateWireError {
    /// The certificate carries a member the task-product wire does not.
    #[error("the certificate carries a member outside the task-product form: {0}")]
    Unsupported(&'static str),
    /// A value has no wire spelling.
    #[error("a value has no wire spelling")]
    Unspelled,
    /// A source/template arm requires the original reference context.
    #[error(transparent)]
    Transition(#[from] crate::TaskProductWireError),
    /// The wire is not a task-product `ZoneCertificate`.
    #[error("{}: {:?}", .0.pointer, .0.reason)]
    Shape(crate::TaskProductShapeRefusal),
}

impl From<crate::TaskProductShapeRefusal> for ZoneCertificateWireError {
    fn from(refusal: crate::TaskProductShapeRefusal) -> Self {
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

impl From<crate::TaskProductShapeRefusal> for ZoneCertificateReferenceError {
    fn from(value: crate::TaskProductShapeRefusal) -> Self {
        Self::Wire(value.into())
    }
}

impl ReferenceScope<'_, '_, '_, '_> {
    /// Retain the existing typed certificate writer's complete output, using
    /// its original timed-source authority and this scope for every nested arm.
    ///
    /// # Errors
    /// Preserves native certificate shape, codec and resource refusals.
    #[implements("FR-940-AC-61", "FR-277-AC-14")]
    pub fn retain_zone_certificate<O>(
        &mut self,
        certificate: &crate::ZoneCertificate<O>,
        identity: Value,
        source: Option<&fsl_eval::simulation::model::TimedSystem<'_, '_>>,
    ) -> Result<ReferenceOutput, ReferenceOutputError> {
        let value = certificate.to_wire_with_references(identity, source, self)?;
        self.retain_value(value).map_err(Into::into)
    }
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
    /// Retain a carrier whose typed slots were already converted by their
    /// respective runtime contexts. This performs no reference lookup, so a
    /// multi-model tuple does not select one model as another's authority.
    ///
    /// # Errors
    /// Original caller work/storage, cancellation and complete byte refusals.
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

    fn retain_value(&mut self, value: Value) -> Result<ReferenceOutput, ReferenceCodecError> {
        let value = super::json::DeepJson(Some(value));
        let bytes = std::mem::size_of::<super::json::DeepJson>()
            .checked_add(2 * std::mem::size_of::<usize>())
            .ok_or_else(|| self.resource_overflow())?;
        self.resource_reserve(bytes)?;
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
            self.resource_reserve(20)?;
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

#[cfg(test)]
mod tests {
    use super::ReferenceOutputKind;
    use crate::reference_codec::{ReferenceCodecError, ReferenceFailure, ReferenceRuntime};
    use filament_exact::{Cancel, IntegerDecimalBudget, Reservation, ReservationDenied};
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    struct Budget {
        work: u64,
        storage: usize,
        work_bound: u64,
        storage_bound: usize,
    }

    impl Budget {
        fn measured() -> Self {
            Self {
                work: 0,
                storage: 0,
                work_bound: 10_000_000,
                storage_bound: 10_000_000,
            }
        }
    }

    impl Reservation for Budget {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            let next = self.storage.checked_add(bytes).ok_or(ReservationDenied)?;
            if next > self.storage_bound {
                return Err(ReservationDenied);
            }
            self.storage = next;
            Ok(())
        }
    }

    impl IntegerDecimalBudget for Budget {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            let next = self.work.checked_add(units).ok_or(ReservationDenied)?;
            if next > self.work_bound {
                return Err(ReservationDenied);
            }
            self.work = next;
            Ok(())
        }
    }

    fn native_reference(codec: &crate::ReferenceCodec<'_, '_, '_>) -> Value {
        let ReferenceRuntime::Call(objects) = &codec.runtime else {
            panic!("the authentic fixture uses its direct-call environment");
        };
        let reference = objects.references().first().expect("fixture reference");
        fsl_eval::simulation::model::value_json(&filament_exact::Value::Reference(
            reference.clone(),
        ))
        .expect("native reference value")
    }

    #[test]
    #[trace("FR-940-AC-61", "FR-267-AC-32")]
    #[trace("FSpec-FR-181-AC-21")]
    fn backend_output_uses_explicit_identity_conventions_and_identity_only_inspection() {
        crate::reference_codec::tests::with_carrier_codec(|codec| {
            let mut native = native_reference(codec);
            native["identity"] = "6162".into();
            let cancel = Cancel::new();
            let mut budget = Budget::measured();
            let mut scope = codec.scope(
                &mut budget,
                &cancel,
                64,
                filament_canonical::Limits::new(1_000_000),
            );
            let text = scope
                .encode_output(&native, ReferenceOutputKind::NativeValue)
                .unwrap();
            let wire = scope
                .encode_output(&native, ReferenceOutputKind::NativeWireValue)
                .unwrap();
            assert_eq!(text["identity"], "36313632");
            assert_eq!(wire["identity"], "6162");
            assert_eq!(text["object_type"], native["object_type"]);
            assert_eq!(wire["object_type"], native["object_type"]);
            assert_eq!(
                scope
                    .encode_output(&wire, ReferenceOutputKind::BackendValue)
                    .unwrap(),
                wire
            );
            let mut malformed = native;
            malformed["identity"] = "AB".into();
            assert!(
                matches!(scope.encode_output(&malformed, ReferenceOutputKind::NativeWireValue),
                Err(ReferenceCodecError::Refused { reason: ReferenceFailure::InvalidIdentity, pointer })
                    if pointer == "/identity")
            );
        });
    }

    #[test]
    #[trace("FR-940-AC-61", "FR-277-AC-14")]
    #[trace("FSpec-FR-181-AC-21")]
    fn analysis_output_converts_typed_slots_and_preserves_opaque_metadata() {
        crate::reference_codec::tests::with_carrier_codec(|codec| {
            let mut reference = native_reference(codec);
            reference["identity"] = "6162".into();
            let effective_type = reference["object_type"].clone();
            let opaque = json!({"type": "reference", "identity": "not a runtime reference"});
            let input = json!({"kind": "formula", "over_binding": reference,
                "prefix": [{"transition": {"type": "transition", "operation": "tick",
                    "receiver": reference, "arguments": [
                        {"type": "json_object", "value": opaque.to_string()},
                        {"type": "option", "value": reference}]} }],
                "loop": [], "metadata": opaque});
            let cancel = Cancel::new();
            let mut budget = Budget::measured();
            let actual = codec
                .scope(
                    &mut budget,
                    &cancel,
                    64,
                    filament_canonical::Limits::new(1_000_000),
                )
                .encode_output(&input, ReferenceOutputKind::Temporal)
                .unwrap();
            assert_eq!(actual["metadata"], opaque);
            assert_eq!(
                actual["prefix"][0]["transition"]["arguments"][0]["value"],
                opaque.to_string()
            );
            for reference in [
                &actual["over_binding"],
                &actual["prefix"][0]["transition"]["receiver"],
                &actual["prefix"][0]["transition"]["arguments"][1]["value"],
            ] {
                assert_eq!(reference["object_type"], effective_type, "{reference}");
                assert_eq!(reference["identity"], "6162");
            }
            let expected =
                filament_canonical::to_vec(&actual, filament_canonical::Limits::new(1_000_000))
                    .unwrap();
            let bytes = u64::try_from(expected.len()).unwrap();
            let mut exact = Budget::measured();
            assert_eq!(
                codec
                    .scope(
                        &mut exact,
                        &cancel,
                        64,
                        filament_canonical::Limits::new(bytes)
                    )
                    .encode_output(&input, ReferenceOutputKind::Temporal)
                    .unwrap(),
                actual
            );
            let mut short = Budget::measured();
            assert!(
                matches!(codec.scope(&mut short, &cancel, 64, filament_canonical::Limits::new(bytes - 1))
                .encode_output(&input, ReferenceOutputKind::Temporal),
                Err(ReferenceCodecError::Key { source: fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_eval::simulation::EncodingRefusal::Limit(limit)), .. })
                    if limit.setting() == fsl_foundation::Setting::IdentityInputBytes
                        && limit.configured_bound() == bytes - 1 && limit.actual() == u128::from(bytes))
            );
            let mut shared = Budget {
                work_bound: exact.work,
                storage_bound: exact.storage,
                ..Budget::measured()
            };
            let mut scope = codec.scope(
                &mut shared,
                &cancel,
                64,
                filament_canonical::Limits::new(bytes),
            );
            assert_eq!(
                scope
                    .encode_output(&input, ReferenceOutputKind::Temporal)
                    .unwrap(),
                actual
            );
            assert!(matches!(
                scope.encode_output(&input, ReferenceOutputKind::Temporal),
                Err(ReferenceCodecError::Key { .. })
            ));
        });
    }

    #[test]
    #[trace("FR-940-AC-61", "FR-277-AC-14")]
    #[trace("FSpec-FR-181-AC-21")]
    fn proof_basis_converts_all_entry_references_under_one_carrier_limit() {
        crate::reference_codec::tests::with_carrier_codec(|codec| {
            let mut reference = native_reference(codec);
            reference["identity"] = "6162".into();
            let effective_type = reference["object_type"].clone();
            let cancel = Cancel::new();
            for kind in ["exact-value", "value-bounds"] {
                let entry_value = if kind == "exact-value" {
                    json!({"type": "exact", "value": {"numerator": "1", "denominator": "2"}})
                } else {
                    json!({"type": "bounds", "lower": {"numerator": "1", "denominator": "2"},
                        "upper": {"numerator": "1", "denominator": "1"}})
                };
                let native = json!({"type": kind, "entries": [
                    {"initial": 0, "binding": reference, "instance": null,
                        "value": entry_value, "extremum": null},
                    {"initial": 1, "binding": null, "instance": reference,
                        "value": entry_value, "extremum": null}], "reductions": []});
                let original = native.clone();
                let mut budget = Budget::measured();
                let output = codec
                    .scope(
                        &mut budget,
                        &cancel,
                        64,
                        filament_canonical::Limits::new(1_000_000),
                    )
                    .retain_output(&native, ReferenceOutputKind::ProofBasis)
                    .unwrap();
                assert_eq!(native, original);
                assert_eq!(output.form()["entries"][0]["value"], entry_value);
                assert_eq!(output.form()["entries"][1]["value"], entry_value);
                for slot in [
                    &output.form()["entries"][0]["binding"],
                    &output.form()["entries"][1]["instance"],
                ] {
                    assert_eq!(slot["object_type"], effective_type, "{slot}");
                    assert_eq!(slot["identity"], "6162");
                }
                let bytes = u64::try_from(
                    filament_canonical::to_vec(
                        output.form(),
                        filament_canonical::Limits::new(1_000_000),
                    )
                    .unwrap()
                    .len(),
                )
                .unwrap();
                let mut exact = Budget::measured();
                assert_eq!(
                    codec
                        .scope(
                            &mut exact,
                            &cancel,
                            64,
                            filament_canonical::Limits::new(bytes)
                        )
                        .retain_output(&native, ReferenceOutputKind::ProofBasis)
                        .unwrap(),
                    output
                );
                let mut short = Budget::measured();
                assert!(matches!(codec.scope(&mut short, &cancel, 64,
                    filament_canonical::Limits::new(bytes - 1))
                    .retain_output(&native, ReferenceOutputKind::ProofBasis),
                    Err(ReferenceCodecError::Key { source:
                        fsl_eval::simulation::model::ModelKeyError::Encoding(
                            fsl_eval::simulation::EncodingRefusal::Limit(limit)), .. })
                        if limit.setting() == fsl_foundation::Setting::IdentityInputBytes
                            && limit.actual() == u128::from(bytes)));
            }
        });
    }

    #[test]
    #[trace("FR-940-AC-61", "FR-277-AC-14")]
    #[trace("FSpec-FR-181-AC-21")]
    fn simulation_and_task_carriers_convert_typed_steps_and_keep_opaque_states() {
        crate::reference_codec::tests::with_carrier_codec(|codec| {
            let mut reference = native_reference(codec);
            reference["identity"] = "6162".into();
            let effective_type = reference["object_type"].clone();
            let transition = json!({"type": "transition", "operation": "tick",
                "receiver": reference, "arguments": []});
            let state = json!({"type": "reference", "identity": "opaque state payload"});
            let trace = json!({"states": [state], "steps": [{"transition": transition}]});
            let cancel = Cancel::new();
            let mut budget = Budget::measured();
            let mut scope = codec.scope(
                &mut budget,
                &cancel,
                64,
                filament_canonical::Limits::new(1_000_000),
            );
            let trace = scope
                .convert_output_at(&trace, ReferenceOutputKind::SimulationTrace, "/traces/0")
                .unwrap();
            let item = json!({"request_index": 1, "traces": [trace],
                "findings": [{"self": reference}]});
            let item = scope
                .encode_output(&item, ReferenceOutputKind::Simulation)
                .unwrap();
            assert_eq!(item["traces"][0]["states"][0], state);
            for reference in [
                &item["traces"][0]["steps"][0]["transition"]["receiver"],
                &item["findings"][0]["self"],
            ] {
                assert_eq!(reference["object_type"], effective_type, "{reference}");
                assert_eq!(reference["identity"], "6162");
            }
            let task_step = json!({"type": "task-transition", "action": "release",
                "release": transition, "source_transition": transition});
            let input = json!({"request_index": 1, "backend": "en-6", "counterexample": {
                "prefix": [{"transition": task_step, "post_state": state}], "loop": []}});
            let output = scope
                .encode_output(&input, ReferenceOutputKind::TaskCounterexample)
                .unwrap();
            assert_eq!(output["request_index"], 1);
            assert_eq!(output["counterexample"]["prefix"][0]["post_state"], state);
            for arm in ["release", "source_transition"] {
                let reference =
                    &output["counterexample"]["prefix"][0]["transition"][arm]["receiver"];
                assert_eq!(reference["object_type"], effective_type, "{reference}");
                assert_eq!(reference["identity"], "6162");
            }
        });
    }
}
