// SPDX-License-Identifier: AGPL-3.0-or-later
//! CPU-owned live expansion records for the compiled finite-model provider.

use super::native_ir::{
    NativeCandidateWrite, NativeInvariantOutcome, NativeModelIr, NativeObjectLayout,
    NativeStateLayout, NativeValueDomain,
};
use super::{
    contracts, encode, frames, handler_anchor, integer_arithmetic, ModelFinding, ModelSimState,
    ModelSystem, PackedModelState, BROKEN,
};
use crate::context::EvalContext;
use crate::simulation::{Expansion, ExpansionFailure};
use filament_checked::key::DeclarationKey;
use filament_exact::{Integer, IntegerArithmetic, Value, ValueType};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_semantics::model::{
    object_environment::ReferenceOrigins,
    state::{ModelState, StateObject},
};
use ix_trace_rs::implements;

/// Position in one parent's canonical candidate and charging stream.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct NativeExpansionOrdinal(pub u128);

/// Outcome of one charged operation or frame candidate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeExpansionCandidateDisposition {
    /// The operation's precondition admitted this receiver/argument tuple.
    PreconditionAccepted,
    /// The operation's precondition rejected this receiver/argument tuple.
    PreconditionRejected,
    /// The selected frame candidate did not produce a valid post-state.
    FrameRejected,
    /// A valid post-state failed one or more postconditions.
    PostconditionRejected,
    /// A valid post-state passed all postconditions and is a successor.
    Successor,
}

/// One ordered candidate event before any accepted state and transition are
/// materialized. Rejected candidates remain in the event stream for exact
/// accounting and stable range/continuation identities.
pub struct NativeExpansionCandidate<'a> {
    /// Position in the parent's canonical stream.
    pub ordinal: NativeExpansionOrdinal,
    /// Immutable admitted model that owns operation and layout identities.
    pub model: &'a NativeModelIr,
    /// Operation slot in `model.operations`.
    pub operation: u32,
    /// Receiver slot in the packed layout.
    pub receiver: u32,
    /// Finite argument ranks in checked parameter order.
    pub argument_ranks: &'a [u128],
    /// Packed predecessor bytes.
    pub predecessor: &'a [u8],
    /// Candidate disposition, including rejected candidates with no post-state.
    pub disposition: NativeExpansionCandidateDisposition,
    /// Packed successor bytes when frame evaluation produced a state.
    pub post_state: Option<Vec<u8>>,
    /// Explicit writes in frame order, including equal writes.
    pub writes: Vec<NativeCandidateWrite>,
    /// Invariant outcomes in checked clause and receiver order.
    pub invariants: Vec<NativeInvariantOutcome>,
}

/// Ordered invariant findings and the immutable native model that supplies
/// their checked clause and object identities.
pub struct NativeParentFindings<'a> {
    /// Exact model IR used by the compiled provider.
    pub model: &'a NativeModelIr,
    /// Outcomes in checked invariant and canonical object order.
    pub outcomes: Vec<NativeInvariantOutcome>,
}

/// Parent supplied to one live packed expansion.
pub enum NativeExpansionParent<'a> {
    /// An admitted initial or materialized model state.
    State(&'a ModelSimState),
    /// A packed successor previously emitted by this provider.
    Packed(&'a [u8]),
}

/// First semantic failure in one parent's native expansion.
#[derive(Debug, Eq, PartialEq)]
pub struct NativeExpansionStop {
    /// Candidate or invocation position at the failure.
    pub ordinal: NativeExpansionOrdinal,
    /// Original model expansion failure.
    pub failure: ExpansionFailure,
}

/// Provider failure categories remain outside the semantic model result.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeKernelProviderFailure {
    /// Host or device allocation failed.
    Allocation,
    /// Native backend initialization, compilation, or invocation failed.
    Backend,
    /// The provider returned malformed or incomplete packed output.
    MalformedOutput,
}

/// Operational native provider failure at a deterministic stream position.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeExpansionProviderStop {
    /// Candidate or invocation position where the provider failed.
    pub ordinal: NativeExpansionOrdinal,
    /// Non-semantic provider failure category.
    pub failure: NativeKernelProviderFailure,
}

/// Semantic expansion stop or non-semantic provider failure.
#[derive(Debug, Eq, PartialEq)]
pub enum NativeExpansionError {
    /// Exact stop produced by the CPU model semantics.
    Semantic(NativeExpansionStop),
    /// Operational failure from the compiled provider.
    Provider(NativeExpansionProviderStop),
}

/// Synchronous consumer of accepted candidates. The provider waits for the
/// visitor before evaluating a later candidate.
pub type NativeExpansionVisitor<'a> = dyn FnMut(NativeExpansionCandidate<'_>, &mut EvalContext<'_>) -> Result<(), ExpansionFailure>
    + 'a;

type ModelExpansion = Expansion<ModelTransition, ModelSimState, ModelFinding>;

#[derive(Debug)]
enum MaterializeError {
    Semantic(ExpansionFailure),
    Provider(NativeKernelProviderFailure),
}

impl From<ExpansionFailure> for MaterializeError {
    fn from(failure: ExpansionFailure) -> Self {
        Self::Semantic(failure)
    }
}

impl MaterializeError {
    fn at(self, ordinal: NativeExpansionOrdinal) -> NativeExpansionError {
        match self {
            Self::Semantic(failure) => semantic(ordinal, failure),
            Self::Provider(failure) => provider(ordinal, failure),
        }
    }
}

fn semantic(ordinal: NativeExpansionOrdinal, failure: ExpansionFailure) -> NativeExpansionError {
    NativeExpansionError::Semantic(NativeExpansionStop { ordinal, failure })
}

fn provider(
    ordinal: NativeExpansionOrdinal,
    failure: NativeKernelProviderFailure,
) -> NativeExpansionError {
    NativeExpansionError::Provider(NativeExpansionProviderStop { ordinal, failure })
}

fn malformed() -> MaterializeError {
    MaterializeError::Provider(NativeKernelProviderFailure::MalformedOutput)
}

fn allocation() -> MaterializeError {
    MaterializeError::Provider(NativeKernelProviderFailure::Allocation)
}

impl ModelSystem<'_> {
    /// Stage the compiled parent's complete expansion in the compatibility
    /// representation used by EN-1's current FIFO. The caller retains charge
    /// arbitration, graph admission, and replay.
    ///
    /// # Errors
    /// Original expansion stops and operational provider failures are
    /// returned separately. An installed provider must supply both phases.
    #[implements("FR-1070-AC-1", "FR-120-AC-11")]
    pub fn materialize_native_expansion(
        &self,
        predecessor: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelExpansion, NativeExpansionError> {
        let root = NativeExpansionOrdinal(0);
        let packed = self
            .pack_state(predecessor, ctx)
            .map_err(|stop| semantic(root, stop))?
            .ok_or_else(|| malformed().at(root))?;
        let parent = self
            .native_invariant_outcomes(NativeExpansionParent::Packed(packed.bytes()), ctx)
            .ok_or_else(|| provider(root, NativeKernelProviderFailure::Backend))??;
        let model = parent.model;
        let mut expansion = ModelExpansion {
            successors: Vec::new(),
            findings: self
                .materialize_native_findings(predecessor, parent, ctx)
                .map_err(|error| error.at(root))?,
        };
        expansion.findings.extend(
            contracts::member_bounds_alone(self, predecessor, ctx)
                .map_err(|stop| semantic(root, stop))?,
        );
        let mut operational = None;
        let mut last_ordinal = None;
        let result = self.native_expand_live(
            NativeExpansionParent::Packed(packed.bytes()),
            ctx,
            &mut |candidate, ctx| {
                let ordinal = candidate.ordinal;
                if !std::ptr::eq(candidate.model, model)
                    || candidate.predecessor != packed.bytes()
                    || last_ordinal.is_some_and(|last| last >= ordinal)
                {
                    operational
                        .get_or_insert((ordinal, NativeKernelProviderFailure::MalformedOutput));
                    return Err(ExpansionFailure::fault(BROKEN));
                }
                last_ordinal = Some(ordinal);
                if candidate.disposition != NativeExpansionCandidateDisposition::Successor {
                    return Ok(());
                }
                let staged = self.materialize_native_candidate(predecessor, candidate, ctx);
                match staged {
                    Ok(successor) => {
                        if expansion.successors.try_reserve(1).is_err() {
                            operational
                                .get_or_insert((ordinal, NativeKernelProviderFailure::Allocation));
                            return Err(ExpansionFailure::fault(BROKEN));
                        }
                        expansion.successors.push(successor);
                        Ok(())
                    }
                    Err(MaterializeError::Semantic(stop)) => Err(stop),
                    Err(MaterializeError::Provider(failure)) => {
                        operational.get_or_insert((ordinal, failure));
                        Err(ExpansionFailure::fault(BROKEN))
                    }
                }
            },
        );
        // The visitor's failure value stops enumeration synchronously. The
        // actual operational cause remains with this adapter.
        if let Some((ordinal, failure)) = operational {
            return Err(provider(ordinal, failure));
        }
        let charged =
            result.ok_or_else(|| provider(root, NativeKernelProviderFailure::Backend))??;
        if let Some(last) = last_ordinal.filter(|last| last.0 >= u128::from(charged)) {
            return Err(malformed().at(last));
        }
        Ok(expansion)
    }

    fn materialize_native_candidate(
        &self,
        predecessor: &ModelSimState,
        candidate: NativeExpansionCandidate<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<(ModelTransition, ModelSimState), MaterializeError> {
        let layout = &candidate.model.layout;
        let tail = layout.bit_len % 8;
        if !candidate.invariants.is_empty()
            || candidate
                .post_state
                .as_ref()
                .is_none_or(|state| state.len() != layout.bit_len.div_ceil(8))
            || (tail != 0
                && candidate
                    .post_state
                    .as_ref()
                    .and_then(|state| state.last())
                    .is_some_and(|last| last >> tail != 0))
        {
            return Err(malformed());
        }
        let operation = candidate
            .model
            .operations
            .get(candidate.operation as usize)
            .ok_or_else(malformed)?;
        let receiver = object(layout, candidate.receiver)?;
        let receiver_key = object_key(receiver)?;
        let before = predecessor.state();
        let receiver_state = state_object(before, receiver, receiver_key).ok_or_else(malformed)?;
        let reference = self
            .model
            .object_reference(
                &receiver_state.type_identity,
                receiver_key,
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(frames::admission_stop)?;
        if !self.native_operation_applies(reference.object_type(), &operation.declaration) {
            return Err(malformed());
        }
        let application = self
            .applications
            .get(reference.object_type())
            .into_iter()
            .flatten()
            .find(|application| application.key == operation.declaration)
            .ok_or_else(malformed)?;
        let parameters = application.declaration.parameters();
        if parameters.len() != candidate.argument_ranks.len()
            || parameters.len() != operation.parameters.len()
        {
            return Err(malformed());
        }
        let mut arguments = Vec::new();
        arguments
            .try_reserve_exact(parameters.len())
            .map_err(|_| allocation())?;
        for (((_, value_type), parameter), &rank) in parameters
            .iter()
            .zip(&operation.parameters)
            .zip(candidate.argument_ranks)
        {
            let value = native_value_from_ordinal(value_type, &parameter.domain, rank, ctx)?;
            arguments.push(frames::text_of(&value, self.typing())?);
        }
        let receiver_text = encode::reference_enc(&reference)
            .canonical_text(frames::text_limits())
            .map_err(|_| malformed())?;
        let transition = ModelTransition::new(
            application.text.clone(),
            Some(receiver_text),
            arguments,
            frames::text_limits(),
        )
        .map_err(|_| malformed())?;

        let packed_layout = self.packed_layout(ctx)?.ok_or_else(malformed)?;
        let packed =
            PackedModelState::from_native_bytes(candidate.post_state.ok_or_else(malformed)?);
        let post = packed_layout
            .unpack(&packed, ctx.bounds(), ctx.builder())
            .map_err(ExpansionFailure::from_stop)?
            .ok_or_else(malformed)?;
        let (created, deleted) = membership_effects(layout, before, &post)?;
        let effect = self.native_effect_for_candidate(before, &post, &created, &deleted, ctx)?;
        let anchor = handler_anchor(&application.text);
        let Some((indices, _)) = predecessor.origin_custody() else {
            return Ok((transition, predecessor.reached(post, anchor, effect)));
        };
        if candidate.writes.is_empty() {
            return Ok((transition, predecessor.reached(post, anchor, effect)));
        }
        let mut fields = Vec::new();
        fields
            .try_reserve_exact(candidate.writes.len())
            .map_err(|_| allocation())?;
        for write in candidate.writes {
            let layout_object = object(layout, write.object)?;
            let key = object_key(layout_object)?;
            let state = state_object(&post, layout_object, key).ok_or_else(malformed)?;
            let declaration = layout_object
                .variants
                .iter()
                .find(|variant| variant.declaration == state.type_identity)
                .and_then(|variant| {
                    variant
                        .fields
                        .iter()
                        .find(|field| field.index == write.field)
                })
                .map(|field| &field.declaration)
                .ok_or_else(malformed)?;
            let field = self
                .fields
                .get(&state.type_identity)
                .and_then(|fields| fields.iter().find(|field| &field.key == declaration))
                .ok_or_else(malformed)?;
            fields.push((&layout_object.identity.population, key, field));
        }
        let origins = ReferenceOrigins::default();
        let rows = self
            .model
            .field_origin_rows_with_budget(
                indices,
                fields
                    .into_iter()
                    .map(|(population, key, field)| (population, key, field, &origins)),
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(frames::preparation_stop)?;
        let delta = indices
            .with_delta_with_budget(rows, ctx.bounds(), ctx.builder())
            .map_err(frames::preparation_stop)?;
        Ok((
            transition,
            predecessor.reached_with_origins(post, anchor, effect, delta),
        ))
    }

    fn materialize_native_findings(
        &self,
        state: &ModelSimState,
        findings: NativeParentFindings<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<ModelFinding>, MaterializeError> {
        let mut materialized = Vec::new();
        for outcome in findings
            .outcomes
            .into_iter()
            .filter(|outcome| outcome.violated)
        {
            let claim = findings
                .model
                .invariants
                .get(outcome.invariant as usize)
                .ok_or_else(malformed)?;
            let layout = object(
                &findings.model.layout,
                outcome.object.ok_or_else(malformed)?,
            )?;
            let key = object_key(layout)?;
            let instance = state_object(state.state(), layout, key).ok_or_else(malformed)?;
            let self_object = self
                .model
                .object_reference(&instance.type_identity, key, ctx.bounds(), ctx.builder())
                .map_err(frames::admission_stop)?;
            materialized.try_reserve(1).map_err(|_| allocation())?;
            materialized.push(ModelFinding::InvariantViolated {
                clause: claim.name.clone(),
                self_object,
                anchor: state.required_anchor()?.clone(),
            });
        }
        Ok(materialized)
    }
}

fn object(layout: &NativeStateLayout, index: u32) -> Result<&NativeObjectLayout, MaterializeError> {
    layout.objects.get(index as usize).ok_or_else(malformed)
}

fn object_key(object: &NativeObjectLayout) -> Result<&str, MaterializeError> {
    std::str::from_utf8(&object.identity.key).map_err(|_| malformed())
}

fn state_object<'a>(
    state: &'a ModelState,
    object: &NativeObjectLayout,
    key: &str,
) -> Option<&'a StateObject> {
    state
        .populations
        .get(&object.identity.population)?
        .get(key)
        .map(AsRef::as_ref)
}

type Membership = Vec<(DeclarationKey, String)>;

fn membership_effects(
    layout: &NativeStateLayout,
    pre: &ModelState,
    post: &ModelState,
) -> Result<(Membership, Membership), MaterializeError> {
    let mut created = Vec::new();
    let mut deleted = Vec::new();
    for object in &layout.objects {
        let key = object_key(object)?;
        let from = state_object(pre, object, key);
        let to = state_object(post, object, key);
        let effects = match (from, to) {
            (None, Some(_)) => &mut created,
            (Some(_), None) => &mut deleted,
            (Some(from), Some(to)) if from.type_identity != to.type_identity => {
                return Err(malformed());
            }
            _ => continue,
        };
        effects.try_reserve(1).map_err(|_| allocation())?;
        effects.push((object.identity.population.clone(), key.to_owned()));
    }
    Ok((created, deleted))
}

fn native_value_from_ordinal(
    value_type: &ValueType,
    domain: &NativeValueDomain,
    ordinal: u128,
    ctx: &EvalContext<'_>,
) -> Result<Value, MaterializeError> {
    use NativeValueDomain as Domain;
    let value = match (value_type, domain) {
        (ValueType::Boolean, Domain::Boolean) if ordinal <= 1 => Value::Boolean(ordinal != 0),
        (ValueType::Float(shape), Domain::Binary64)
            if shape.width() == filament_exact::IeeeWidth::Binary64 =>
        {
            let bits = u64::try_from(ordinal).map_err(|_| malformed())?;
            Value::Float(filament_exact::IeeeValue::binary64(bits))
        }
        (
            ValueType::Int(_) | ValueType::Integer,
            Domain::Integer {
                lower_value,
                upper_value,
                ..
            },
        ) => {
            let offset = u64::try_from(ordinal).map_err(|_| malformed())?;
            let value = integer_arithmetic(
                IntegerArithmetic::Add(lower_value, &Integer::from(offset)),
                ctx,
            )
            .map_err(ExpansionFailure::from_stop)?;
            if &value > upper_value.as_ref() {
                return Err(malformed());
            }
            Value::Integer(value)
        }
        (ValueType::Enum(shape), Domain::Enumeration { variants, .. }) => {
            let index = usize::try_from(ordinal).map_err(|_| malformed())?;
            let variant = variants.get(index).ok_or_else(malformed)?;
            if shape.variants().nth(index) != Some(variant) {
                return Err(malformed());
            }
            Value::Enum(
                filament_exact::EnumMember::construct(
                    variant.clone(),
                    u32::try_from(index).map_err(|_| malformed())?,
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(ExpansionFailure::from_stop)?,
            )
        }
        (ValueType::Reference(effective), Domain::Reference { identities, .. }) => {
            let index = usize::try_from(ordinal).map_err(|_| malformed())?;
            let reference = identities
                .get(index)
                .filter(|reference| reference.reference.object_type() == effective)
                .ok_or_else(malformed)?;
            Value::Reference(reference.reference.clone())
        }
        (ValueType::Option(shape), Domain::Optional { inner, .. }) => {
            let payload = ordinal
                .checked_sub(1)
                .map(|rank| native_value_from_ordinal(shape.payload(), inner, rank, ctx))
                .transpose()?;
            let payload_type = shape
                .payload()
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(ExpansionFailure::from_stop)?;
            match filament_exact::OptionValue::construct_admitted(
                payload_type,
                payload,
                ctx.bounds(),
                ctx.builder(),
            ) {
                filament_exact::Outcome::Completed(value) => value,
                filament_exact::Outcome::Stopped(stop) => {
                    return Err(ExpansionFailure::from_stop(stop).into());
                }
            }
        }
        _ => return Err(malformed()),
    };
    Ok(value)
}
