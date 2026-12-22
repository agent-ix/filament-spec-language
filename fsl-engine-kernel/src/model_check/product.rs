// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-018 SM-3, SM-4 and EN-1: a product over the existing transition seam.

use super::graph::{ReconstructionError, RetainedTransitionSystem, StateRebuildError};
use filament_canonical as canonical_api;
use filament_canonical::{Encode, Sink, Writer};
use fsl_eval::context::EvalContext;
use fsl_eval::hyper::{
    HyperProduct, HyperReconstruction, HyperReconstructionError, ProjectedProduct, WitnessProduct,
};
use fsl_eval::simulation::model::{ModelKeyError, ModelRestoreError};
use fsl_eval::simulation::{
    Expansion, ExpansionFailure, Footprint, InitialStream, OfferedReductions, PackedPayload,
    TransitionSystem,
};
use ix_trace_rs::implements;

/// Both components of a product state, preserved independently.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProductState<M, P> {
    /// The original model state.
    pub model: M,
    /// The property state after reading this position.
    pub property: P,
}

/// Independently supplied canonical keys of the two product components.
pub struct ProductKey<M, P> {
    /// Model component's full key.
    pub model: M,
    /// Property component's full key, independent of materialization order.
    pub property: P,
}

trait ProductKeyWriter<M, P> {
    type Error;

    fn begin_array(&mut self) -> Result<(), Self::Error>;
    fn model(&mut self, model: &M) -> Result<(), Self::Error>;
    fn property(&mut self, property: &P) -> Result<(), Self::Error>;
    fn end_array(&mut self) -> Result<(), Self::Error>;
}

fn encode_product_key<W, M, P>(writer: &mut W, model: &M, property: &P) -> Result<(), W::Error>
where
    W: ProductKeyWriter<M, P>,
{
    writer.begin_array()?;
    writer.model(model)?;
    writer.property(property)?;
    writer.end_array()
}

impl<S: Sink + ?Sized, M: Encode, P: Encode> ProductKeyWriter<M, P>
    for filament_canonical::Writer<'_, S>
{
    type Error = filament_canonical::Error;

    fn begin_array(&mut self) -> Result<(), Self::Error> {
        Writer::begin_array(self)
    }

    fn model(&mut self, model: &M) -> Result<(), Self::Error> {
        model.encode_into(self)
    }

    fn property(&mut self, property: &P) -> Result<(), Self::Error> {
        property.encode_into(self)
    }

    fn end_array(&mut self) -> Result<(), Self::Error> {
        Writer::end_array(self)
    }
}

impl<M: Encode, P: Encode> Encode for ProductKey<M, P> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        encode_product_key(writer, &self.model, &self.property)
    }
}

#[derive(Clone, Copy)]
struct CanonicalValueRef<'a>(&'a canonical_api::CanonicalValue);

impl canonical_api::Encode for CanonicalValueRef<'_> {
    fn encode_into<S: canonical_api::Sink + ?Sized>(
        &self,
        writer: &mut canonical_api::Writer<'_, S>,
    ) -> Result<(), canonical_api::Error> {
        writer.canonical_value(self.0)
    }
}

impl<P: canonical_api::Encode> ProductKey<canonical_api::CanonicalValue, P> {
    /// Encode a product key through its typed encoder, reusing a validated
    /// canonical model key.
    pub fn canonical_bytes_with_model_value(
        model: &canonical_api::CanonicalValue,
        property: P,
        max_bytes: u64,
    ) -> Result<Vec<u8>, filament_canonical::Error> {
        let key = ProductKey {
            model: CanonicalValueRef(model),
            property,
        };
        let mut bytes = Vec::new();
        canonical_api::encode_in_order_with_reservation(
            &mut bytes,
            &key,
            canonical_api::Limits::new(max_bytes),
            &mut Unmetered,
        )
        .map_err(legacy_error)?;
        Ok(bytes)
    }
}

impl<P: canonical_api::Encode> ProductKey<canonical_api::CanonicalValue, P> {
    /// Validate bytes previously returned by the canonical state-key encoder.
    pub fn read_model_value(
        model: &[u8],
        max_input_bytes: u64,
    ) -> Result<canonical_api::CanonicalValue, filament_canonical::Error> {
        canonical_api::CanonicalValue::new(model, max_input_bytes).map_err(|error| match error {
            canonical_api::CanonicalValueError::Read(canonical_api::ReadError::Limit(limit)) => {
                legacy_error(canonical_api::Error::Limit(limit))
            }
            canonical_api::CanonicalValueError::Read(canonical_api::ReadError::Allocation {
                requested,
            }) => filament_canonical::Error::Allocation { requested },
            canonical_api::CanonicalValueError::Encode(error) => legacy_error(error),
            canonical_api::CanonicalValueError::Read(_)
            | canonical_api::CanonicalValueError::NotCanonical => {
                filament_canonical::Error::Internal {
                    invariant: "canonical-model-key-can-be-read",
                }
            }
            _ => filament_canonical::Error::Internal {
                invariant: "canonical-model-key-error-is-classified",
            },
        })
    }
}

fn legacy_error(error: canonical_api::Error) -> filament_canonical::Error {
    match error {
        canonical_api::Error::Limit(limit) => {
            filament_canonical::Error::Limit(filament_canonical::LimitExceeded {
                kind: match limit.kind {
                    canonical_api::LimitKind::CanonicalBytes => {
                        filament_canonical::LimitKind::CanonicalBytes
                    }
                    canonical_api::LimitKind::InputBytes => {
                        filament_canonical::LimitKind::InputBytes
                    }
                    canonical_api::LimitKind::WorkingBytes => {
                        filament_canonical::LimitKind::WorkingBytes
                    }
                    canonical_api::LimitKind::ObjectBytes => {
                        filament_canonical::LimitKind::ObjectBytes
                    }
                    _ => filament_canonical::LimitKind::CanonicalBytes,
                },
                bound: limit.bound,
                required: limit.required,
            })
        }
        canonical_api::Error::Allocation { requested } => {
            filament_canonical::Error::Allocation { requested }
        }
        _ => filament_canonical::Error::Internal {
            invariant: "canonical-api-error-maps-to-legacy-refusal",
        },
    }
}

struct Unmetered;

impl canonical_api::Reservation for Unmetered {
    fn reserve(&mut self, _bytes: usize) -> Result<(), canonical_api::ReservationDenied> {
        Ok(())
    }
}

/// A graph-local edge identity; terminal stutter cannot alias a model step.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProductTransition<T> {
    /// An unchanged transition identity from the model.
    Model(T),
    /// SM-4's infinite terminal repetition, with no model operation.
    TerminalStutter,
    /// FR-380's abstract stutter closure, with no enabled model operation.
    StutterClosure,
}

impl<T: Encode> Encode for ProductTransition<T> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        match self {
            Self::Model(identity) => {
                writer.string("model")?;
                identity.encode_into(writer)?;
            }
            Self::TerminalStutter => writer.string("terminal-stutter")?,
            Self::StutterClosure => writer.string("stutter-closure")?,
        }
        writer.end_array()
    }
}

/// A finding retains which component produced it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProductFinding<M, P> {
    /// A finding from the model's expansion.
    Model(M),
    /// A property finding, including closed-boundary findings.
    Property(P),
}

/// Adapter for a supplied property state machine, not a formula translator.
///
/// The adapter owns letter evaluation and state advancement. `initial` reads
/// position zero; `advance` reads the post-state with the actual edge identity.
/// Implementations must put every fact affecting future moves into their key.
pub trait PropertyComponent<M: TransitionSystem> {
    /// Property state after reading a position.
    type State;
    /// Full canonical property key.
    type Key: Encode;
    /// Findings exposed without interpretation by the product.
    type Finding: Clone + Eq + std::fmt::Debug;

    /// States after reading the model's initial position, yielded on demand.
    fn initial(&self, model: &M::State) -> impl Iterator<Item = Self::State> + use<Self, M>;
    /// Canonical key of a property state.
    fn key(&self, state: &Self::State) -> Self::Key;
    /// Property moves on a concrete model step or terminal repetition.
    ///
    /// # Errors
    /// Returns the original expansion stop when letter evaluation cannot run.
    fn advance(
        &self,
        state: &Self::State,
        source: &M::State,
        transition: &ProductTransition<M::TransitionId>,
        target: &M::State,
    ) -> Result<Vec<Self::State>, ExpansionFailure>;
    /// Findings at this position.
    ///
    /// # Errors
    /// Returns the original property evaluation stop.
    fn findings(
        &self,
        state: &Self::State,
        model: &M::State,
    ) -> Result<Vec<Self::Finding>, ExpansionFailure>;
    /// Close a bounded terminal execution with the profile's boundary rule.
    ///
    /// No model step is synthesized. The supplied monitor owns false-extension
    /// and constant handling, and reports its closure findings here.
    ///
    /// # Errors
    /// Returns the original monitor closure stop.
    fn close(
        &self,
        state: &Self::State,
        model: &M::State,
    ) -> Result<Vec<Self::Finding>, ExpansionFailure>;
}

/// The initial states of a product: each model initial state with each
/// property state read at it, one model state pulled at a time.
struct ProductInitial<'s, M: TransitionSystem, P: PropertyComponent<M>, S> {
    models: S,
    property: &'s P,
    current: Pending<'s, M::State, P::State>,
}

/// A model initial state with the property states still to be read at it.
type Pending<'s, Model, Property> = Option<(Model, Box<dyn Iterator<Item = Property> + 's>)>;

impl<'s, M, P, S> InitialStream<ProductState<M::State, P::State>, M::InitialError>
    for ProductInitial<'s, M, P, S>
where
    M: TransitionSystem + 's,
    M::State: Clone,
    P: PropertyComponent<M> + 's,
    S: InitialStream<M::State, M::InitialError>,
{
    fn next_with(
        &mut self,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<ProductState<M::State, P::State>, M::InitialError>> {
        loop {
            if let Some((model, properties)) = &mut self.current {
                if let Some(property) = properties.next() {
                    return Some(Ok(ProductState {
                        model: model.clone(),
                        property,
                    }));
                }
                self.current = None;
            }
            match self.models.next_with(ctx)? {
                Ok(model) => {
                    let properties: Box<dyn Iterator<Item = P::State> + 's> =
                        Box::new(self.property.initial(&model));
                    self.current = Some((model, properties));
                }
                Err(refusal) => return Some(Err(refusal)),
            }
        }
    }
}

/// A model/property product using FR-101's actual `TransitionSystem` seam.
pub struct Product<'a, M, P> {
    model: &'a M,
    property: &'a P,
    infinite: bool,
}

impl<'a, M, P> Product<'a, M, P> {
    /// A bounded product: terminal executions close through the monitor.
    pub const fn bounded(model: &'a M, property: &'a P) -> Self {
        Self {
            model,
            property,
            infinite: false,
        }
    }
    /// An infinite product: terminal executions advance along stutter steps.
    pub const fn infinite(model: &'a M, property: &'a P) -> Self {
        Self {
            model,
            property,
            infinite: true,
        }
    }
}

impl<M, P> TransitionSystem for Product<'_, M, P>
where
    M: TransitionSystem,
    M::State: Clone + std::fmt::Debug,
    P: PropertyComponent<M>,
{
    type State = ProductState<M::State, P::State>;
    type TransitionId = ProductTransition<M::TransitionId>;
    type Key = ProductKey<M::Key, P::Key>;
    type Finding = ProductFinding<M::Finding, P::Finding>;

    type InitialError = M::InitialError;

    fn initial_iter(&self) -> impl InitialStream<Self::State, Self::InitialError> + '_ {
        ProductInitial::<'_, M, P, _> {
            models: self.model.initial_iter(),
            property: self.property,
            current: None,
        }
    }

    fn key(&self, state: &Self::State) -> Self::Key {
        ProductKey {
            model: self.model.key(&state.model),
            property: self.property.key(&state.property),
        }
    }

    fn successors(
        &self,
        state: &Self::State,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionFailure> {
        let expansion = self.model.successors(&state.model, ctx)?;
        let mut findings: Vec<_> = expansion
            .findings
            .into_iter()
            .map(ProductFinding::Model)
            .collect();
        findings.extend(
            self.property
                .findings(&state.property, &state.model)?
                .into_iter()
                .map(ProductFinding::Property),
        );
        let mut steps: Vec<_> = expansion
            .successors
            .into_iter()
            .map(|(identity, model)| (ProductTransition::Model(identity), model))
            .collect();
        if steps.is_empty() {
            if self.infinite {
                steps.push((ProductTransition::TerminalStutter, state.model.clone()));
            } else {
                findings.extend(
                    self.property
                        .close(&state.property, &state.model)?
                        .into_iter()
                        .map(ProductFinding::Property),
                );
            }
        }
        let mut successors = Vec::new();
        for (transition, model) in steps {
            for property in
                self.property
                    .advance(&state.property, &state.model, &transition, &model)?
            {
                successors.push((
                    transition.clone(),
                    ProductState {
                        model: model.clone(),
                        property,
                    },
                ));
            }
        }
        Ok(Expansion {
            successors,
            findings,
        })
    }

    /// ADR-021 EI-4: the product offers the partial-order reduction its
    /// model component offers, and nothing else: the property component is
    /// never reduced.
    fn offered_reductions(&self) -> OfferedReductions {
        OfferedReductions {
            partial_order: self.model.offered_reductions().partial_order,
            ..OfferedReductions::NONE
        }
    }

    /// FR-162: a model transition has its model component's footprint, and
    /// the terminal stutter edge has an empty one, so no ample-set
    /// candidate holds it.
    fn footprint(
        &self,
        transition: &Self::TransitionId,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<Footprint, ExpansionFailure>> {
        match transition {
            ProductTransition::Model(transition) => self.model.footprint(transition, ctx),
            ProductTransition::TerminalStutter | ProductTransition::StutterClosure => {
                Some(Ok(Footprint::default()))
            }
        }
    }
}

impl<M, P> RetainedTransitionSystem for Product<'_, M, P>
where
    M: TransitionSystem,
    M::State: Clone + std::fmt::Debug,
    P: PropertyComponent<M>,
    P::State: Clone + std::fmt::Debug,
{
    type Reconstruction = ProductReconstruction<M::State, P::State>;

    #[implements("FR-101-AC-21")]
    fn reconstruction(
        &self,
        state: &Self::State,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::Reconstruction, ReconstructionError> {
        let model = self
            .model
            .packed_state(&state.model, ctx)
            .map_err(ReconstructionError::Stopped)?
            .map(StoredModelState::Packed)
            .unwrap_or_else(|| StoredModelState::Original(state.model.clone()));
        Ok(ProductReconstruction {
            model,
            property: state.property.clone(),
        })
    }

    #[implements("FR-101-AC-21")]
    fn restore(
        &self,
        reconstruction: &Self::Reconstruction,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::State, StateRebuildError> {
        let model = match &reconstruction.model {
            StoredModelState::Packed(payload) => self
                .model
                .restore_packed_state(payload, ctx)
                .ok_or_else(|| {
                    StateRebuildError::Restore("packed state restore is unavailable".into())
                })?
                .map_err(StateRebuildError::Expansion)?,
            StoredModelState::Original(state) => state.clone(),
        };
        Ok(ProductState {
            model,
            property: reconstruction.property.clone(),
        })
    }
}

/// A hyper product's capture failure; a stop stays the stop.
fn hyper_capture_error(error: HyperReconstructionError) -> ReconstructionError {
    match error {
        HyperReconstructionError::Encoding(error) => ReconstructionError::Encoding(error),
        HyperReconstructionError::Stopped(stop) => ReconstructionError::Stopped(stop),
        HyperReconstructionError::Restore(ModelRestoreError::Key(ModelKeyError::Stopped(stop))) => {
            ReconstructionError::Stopped(ExpansionFailure::from_stop(stop))
        }
        HyperReconstructionError::Restore(_) => {
            ReconstructionError::Encoding(filament_canonical::Error::Internal {
                invariant: "capturing-a-hyper-state-restores-nothing",
            })
        }
    }
}

/// A hyper product's restore failure; a stop stays the stop.
fn hyper_restore_error(error: HyperReconstructionError) -> StateRebuildError {
    match error {
        HyperReconstructionError::Encoding(error) => StateRebuildError::Encoding(error),
        HyperReconstructionError::Restore(error) => super::graph::model_restore_error(error),
        HyperReconstructionError::Stopped(stop) => StateRebuildError::Expansion(stop),
    }
}

// A hyper product holds no context: its components are packed and restored
// under the route's context.
macro_rules! retained_hyper_product {
    ($product:ty) => {
        impl RetainedTransitionSystem for $product {
            type Reconstruction = HyperReconstruction;

            fn reconstruction(
                &self,
                state: &Self::State,
                ctx: &EvalContext<'_>,
            ) -> Result<Self::Reconstruction, ReconstructionError> {
                self.reconstruction_data(state, ctx)
                    .map_err(hyper_capture_error)
            }

            fn restore(
                &self,
                reconstruction: &Self::Reconstruction,
                ctx: &EvalContext<'_>,
            ) -> Result<Self::State, StateRebuildError> {
                self.restore_reconstruction(reconstruction, ctx)
                    .map_err(hyper_restore_error)
            }
        }
    };
}

retained_hyper_product!(HyperProduct<'_, '_>);
retained_hyper_product!(WitnessProduct<'_, '_>);
retained_hyper_product!(ProjectedProduct<'_, '_>);

/// Retained model/product payload, using a model's packed form when available.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProductReconstruction<Model, Property> {
    model: StoredModelState<Model>,
    property: Property,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum StoredModelState<State> {
    Packed(PackedPayload),
    Original(State),
}
