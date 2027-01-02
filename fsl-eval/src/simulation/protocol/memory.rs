// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-027 §2.5 SE-1 to SE-3: the one seam through which the protocol system
//! reaches memory, and [`Sc`], the sequentially consistent model that is the
//! seam's identity (SE-2).

use std::borrow::Cow;

pub(super) mod borrowed;

use filament_canonical::{Encode, Error, Limits, Sink, Writer};
use filament_checked::model::protocol::AccessClass;
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::protocol::AccessOrdering;
use ix_trace_rs::implements;

use std::collections::BTreeSet;

use super::fairness::ProtocolFairness;
use super::footprint::ProtocolLocation;
use super::identity::{
    projected_enc, write_projected, IdentityProjection, IdentityValue, ThreadPath,
};
use super::ra::CarriedView;
use super::race::{AccessRecord, DataRace};
use crate::simulation::footprint::{Footprint, Location};
use crate::simulation::model::encode::{Canonicalizer, Enc};
use crate::simulation::model::{Cell, ModelSimState};

/// The step of a thread a memory model's gate is read for (SE-1 e).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GatedStep {
    /// ST-6.
    Fork,
    /// ST-7.
    Join,
    /// ST-3.
    Send,
    /// ST-4.
    Receive,
    /// ST-1.
    Attempt,
    /// A `fence` with its ordering (SE-5): the gate is the model's fence
    /// rule.
    Fence(AccessOrdering),
}

/// One internal step's typed canonical identity (SE-1 d, FSpec FR-436):
/// `{"type":"memory-step","model":<model>,"step":<step>,"thread":<path>}`.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct MemoryStepId {
    /// The memory model that owns the step.
    pub model: MemoryModelName,
    /// The step's name, such as `flush`.
    pub step: &'static str,
    /// The thread the step is about.
    pub thread: ThreadPath,
}

impl MemoryStepId {
    pub(crate) fn enc(&self) -> Enc {
        projected_enc(self)
    }
}

/// One internal step of a memory model (SE-1 d): its identity and its
/// effect.
#[derive(Clone, Debug)]
pub struct MemoryStep<C> {
    /// The step's identity.
    pub identity: MemoryStepId,
    /// The memory component after the step.
    pub component: C,
    /// The model state after the step.
    pub model: ModelSimState,
}

/// The one shared location of an access (ADR-025 MA-2) and the cell of the
/// model state it names.
#[derive(Clone, Copy, Debug)]
pub struct SharedCell<'a> {
    /// The location.
    pub location: &'a Location,
    /// Its cell.
    pub cell: &'a Cell,
    /// Whether some attempt of the subject accesses the location with no
    /// `ordering` (ADR-025 MA-2): the memory component then holds its race
    /// summary (DR-3).
    pub non_atomic: bool,
}

/// What an attempt's application is, as EN-1 classifies it (FR-220): its
/// class over the shared locations of its weak `parallel`, its ordering,
/// and its one shared location. An attempt outside every weak `parallel`
/// is local.
#[derive(Clone, Copy, Debug)]
pub struct Access<'a> {
    /// The access class.
    pub class: AccessClass,
    /// The attempt's `ordering`.
    pub ordering: Option<AccessOrdering>,
    /// The shared location of a load, store or read-modify-write.
    pub shared: Option<SharedCell<'a>>,
}

impl Access<'_> {
    /// A local access, which applies in place under every model.
    pub fn local() -> Self {
        Self {
            class: AccessClass::Local,
            ordering: None,
            shared: None,
        }
    }
}

/// A step as a memory model's footprint reads it (ADR-025 MR-1).
#[derive(Clone, Copy, Debug)]
pub enum FootprintStep<'a> {
    /// An attempt, as EN-1 classified its application: its class, its
    /// ordering and its one shared location.
    Attempt {
        /// The access class.
        class: AccessClass,
        /// The attempt's `ordering`.
        ordering: Option<AccessOrdering>,
        /// The shared location of a load, store or read-modify-write.
        shared: Option<&'a Location>,
    },
    /// A step the model gates (SE-1 e).
    Gated(GatedStep),
    /// One of the model's own internal steps, and every shared location of
    /// the subject, which its thread may store.
    Memory {
        /// The step's identity.
        identity: &'a MemoryStepId,
        /// The shared locations.
        stored: &'a BTreeSet<Location>,
    },
}

/// A branch of a `parallel` and the memory model that governs it, which
/// selects the memory constraints over the branch's threads (ADR-025 MF-1).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MemoryBranch {
    /// The model governing the `parallel`.
    pub model: MemoryModelName,
    /// The `parallel` node's static declaration path.
    pub parallel: String,
    /// The branch label.
    pub branch: String,
}

/// `buf(thread)`: `thread`'s part of the memory component (ADR-025 MR-1).
pub(crate) fn buffer_location(thread: &ThreadPath) -> Location {
    Location::Protocol(ProtocolLocation::Buffer(thread.clone()))
}

/// The message a load or read-modify-write reads, named by its depth from
/// the mo-last message (ADR-025 RA-2, FR-222): 0 for the mo-last message.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ReadChoice {
    /// The depth.
    pub depth: u64,
}

/// One message a load or read-modify-write may read, and the observation its
/// contracts evaluate over when it reads it (FR-229 "State and
/// observation").
#[derive(Clone, Debug)]
pub struct Read<'s> {
    /// The message read.
    pub choice: ReadChoice,
    /// The model state with the shared location holding that message's
    /// value.
    pub observed: Cow<'s, ModelSimState>,
}

/// A carried memory view as the state key writes it.
#[derive(Clone, Debug)]
pub struct CarriedKey(pub(crate) Enc);

/// The message or slot an access chose (FSpec FR-426 `memory_choice`):
/// `{"read_depth":"<decimal>"}`, `{"slot_depth":"<decimal>"}` or both.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct MemoryChoice {
    /// The depth of the message read.
    pub read_depth: Option<u64>,
    /// The depth of the slot a message was inserted at.
    pub slot_depth: Option<u64>,
}

impl MemoryChoice {
    pub(crate) fn enc(&self) -> Enc {
        projected_enc(self)
    }
}

/// One way a memory model writes an attempt's delta (SE-1 c): the choice
/// that names it, and where the delta went.
#[derive(Clone, Debug)]
pub struct Chosen<C> {
    /// The message or slot chosen; `None` when the model chooses none.
    pub choice: Option<MemoryChoice>,
    /// Where the delta went.
    pub written: Written<C>,
    /// The data race the access completes (ADR-025 DR-4); `None` when it
    /// completes none, and under a model with no race summary.
    pub race: Option<DataRace>,
}

impl<C> Chosen<C> {
    /// The one way a model that chooses nothing, and records no race
    /// summary, writes `written`.
    pub fn only(written: Written<C>) -> Vec<Self> {
        vec![Self {
            choice: None,
            written,
            race: None,
        }]
    }
}

/// Where an attempt's delta went (SE-1 c).
#[derive(Clone, Debug)]
pub enum Written<C> {
    /// The model state and component after the step.
    Applied(Box<ModelSimState>, C),
    /// The model's gate disables this application (SE-1 e), such as a
    /// locked access whose thread's buffer is not empty.
    Disabled,
    /// A store a memory bound does not expand at this state (ADR-025 MB-3).
    Cut,
}

/// ADR-027 SE-1: the memory model a `parallel` runs under, through its
/// eight members.
pub trait MemoryModel {
    /// (a) The memory state, a member of the state key.
    type Component: Clone + Eq + std::fmt::Debug + Encode;

    /// Conservative retained bytes for the owned component and nested
    /// allocations that its canonical encoding does not expose, such as
    /// spare collection capacity. The canonical state key is charged
    /// separately by the analysis cache. A retained value is measured under
    /// the caller's `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of measuring a retained value.
    #[implements("FR-255-AC-42")]
    fn retained_component_bytes(
        &self,
        component: &Self::Component,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
    ) -> Result<usize, filament_exact::Stop> {
        Ok(std::mem::size_of::<Self::Component>().saturating_add(
            filament_canonical::to_vec(component, filament_canonical::Limits::new(u64::MAX))
                .map_or(0, |bytes| bytes.len()),
        ))
    }

    /// Write this owner's component through the caller's admitted canonical writer.
    /// Owners without a funded projection remain explicitly unavailable.
    ///
    /// # Errors
    /// Returns `Unsupported` until the selected owner supplies this capability.
    fn write_component_into<S: Sink + ?Sized>(
        &self,
        _component: &Self::Component,
        _identity: filament_semantic_value::identity_limits::IdentityLimits,
        _writer: &mut Writer<'_, S>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        Err(crate::simulation::model::ModelKeyError::Unsupported(
            "memory component has no admitted identity projection",
        ))
    }

    /// The RFC 8785 bytes of `component` as the state key's `memory` member,
    /// written through the system's canonical writer: the bytes its
    /// [`Encode`] implementation gives under `limits`.
    ///
    /// `None` when `component` has no encoding or exceeds `limits`; the
    /// state key's own encoding then decides the refusal. Only this crate
    /// can name `Canonicalizer`, so only its memory models override this.
    fn key_bytes(
        &self,
        component: &Self::Component,
        _canonical: &Canonicalizer,
        limits: Limits,
    ) -> Option<Vec<u8>> {
        filament_canonical::to_vec(component, limits).ok()
    }

    /// The resolved models (FR-219) this memory model implements: a
    /// protocol subject whose `parallel` resolves to another is refused.
    fn models(&self) -> &'static [MemoryModelName] {
        &[MemoryModelName::Sc]
    }

    /// The caller's method bound when this memory model can cut a write.
    fn write_bound(&self) -> Option<(fsl_foundation::Setting, u64)> {
        None
    }

    /// (a) The component of an initial state.
    fn initial(&self) -> Self::Component;

    /// (b) The observation of the model state `model` that `thread`'s
    /// attempt evaluates its contracts over.
    fn observe<'s>(
        &self,
        component: &Self::Component,
        thread: &ThreadPath,
        model: &'s ModelSimState,
    ) -> Cow<'s, ModelSimState>;

    /// (b) The messages `thread` may read at `shared`, each with the
    /// observation a load or read-modify-write of `shared` evaluates over;
    /// empty when the model gives the thread one observation of every
    /// location ([`MemoryModel::observe`]).
    fn reads<'s>(
        &self,
        _component: &Self::Component,
        _thread: &ThreadPath,
        _model: &'s ModelSimState,
        _shared: &SharedCell<'_>,
    ) -> Vec<Read<'s>> {
        Vec::new()
    }

    /// (c) and (e) Each way `thread`'s attempt `access`, having read `read`,
    /// from `pre` to `post` writes its delta, `post` computed over the
    /// thread's observation; or that the gate disables it, or a memory bound
    /// cuts it. A choice the model prunes has no entry.
    fn write(
        &self,
        component: &Self::Component,
        thread: &ThreadPath,
        access: &Access<'_>,
        read: Option<ReadChoice>,
        pre: &ModelSimState,
        post: ModelSimState,
    ) -> Vec<Chosen<Self::Component>>;

    /// (e) The component after `thread`'s fence of `ordering` (SE-5); `None`
    /// when the model disables it.
    fn fence(
        &self,
        component: &Self::Component,
        _thread: &ThreadPath,
        _ordering: AccessOrdering,
    ) -> Option<Self::Component> {
        Some(component.clone())
    }

    /// The memory view a `send` by `thread` carries with its entry (SE-1
    /// channel effect).
    fn send(&self, _component: &Self::Component, _thread: &ThreadPath) -> Option<CarriedView> {
        None
    }

    /// The component after `thread`'s `receive` of an entry that carried
    /// `carried`.
    fn receive(
        &self,
        component: &Self::Component,
        _thread: &ThreadPath,
        _carried: &CarriedView,
    ) -> Self::Component {
        component.clone()
    }

    /// `carried`, a view a queued `send` carries, after `access`: a write to
    /// a location makes its write Boolean false in every carrier but the
    /// writer's own, and a read its read Boolean (ADR-025 DR-3). A model that
    /// carries no race summary leaves it unchanged.
    fn carried_after(&self, _carried: &mut CarriedView, _access: &AccessRecord) {}

    /// What tells two queued entries of equal bytes apart as a choice: the
    /// whole of `carried`, when the model carries a race summary (a receiver
    /// of either entry may then read other messages, or race where the
    /// other's does not), else `None`.
    fn carried_choice_key(
        &self,
        _component: &Self::Component,
        _carried: &CarriedView,
    ) -> Option<CarriedKey> {
        None
    }

    /// The member name of a queue entry's carried view in the state key:
    /// `view` for a message view, `race` where the view is the race Booleans
    /// alone (FSpec FR-438).
    fn carried_member(&self) -> &'static str {
        "view"
    }

    /// `carried` in the state key, read against `component`.
    fn carried_key(&self, _component: &Self::Component, _carried: &CarriedView) -> CarriedKey {
        CarriedKey(Enc::Null)
    }

    /// (d) The internal steps enabled at (`component`, `model`), each with
    /// its identity and effect.
    fn internal_steps(
        &self,
        component: &Self::Component,
        model: &ModelSimState,
    ) -> Vec<MemoryStep<Self::Component>>;

    /// (e) Whether `thread`'s `step` is enabled by the model.
    fn gate(&self, component: &Self::Component, thread: &ThreadPath, step: GatedStep) -> bool;

    /// (f) The component after `parent` forks `branches` of a `parallel`
    /// whose resolved model is `model`, over the shared locations `shared`
    /// at the model state `state`.
    fn split(
        &self,
        component: &Self::Component,
        parent: &ThreadPath,
        branches: &[ThreadPath],
        model: MemoryModelName,
        shared: &[SharedCell<'_>],
        state: &ModelSimState,
    ) -> Self::Component;

    /// (f) The component after `parent` joins `branches`.
    fn merge(
        &self,
        component: &Self::Component,
        parent: &ThreadPath,
        branches: &[ThreadPath],
    ) -> Self::Component;

    /// (g) The model state a temporal atom reads each location of.
    fn atom_values<'s>(
        &self,
        component: &Self::Component,
        model: &'s ModelSimState,
    ) -> Cow<'s, ModelSimState>;

    /// (h) The constraints the model adds to every infinite-trace clause,
    /// with a `memory` origin, over `branches`, every branch of every
    /// `parallel` of the protocol with the model that governs it.
    fn fairness(&self, branches: &[MemoryBranch]) -> Vec<ProtocolFairness>;

    /// ADR-025 MR-1: add to `footprint`, `thread`'s `step`'s protocol and
    /// model footprint, the memory-component locations it reads, writes or
    /// is enabled by, and take out a model write the model does not apply in
    /// place; `false` when `step` is not a step of this model at
    /// `component`.
    fn footprint(
        &self,
        component: &Self::Component,
        thread: &ThreadPath,
        step: FootprintStep<'_>,
        shared: &BTreeSet<Location>,
        footprint: &mut Footprint,
    ) -> bool;
}

/// SE-2: the sequentially consistent memory model.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Sc;

/// `Sc`'s component: empty. It encodes as the empty `map`, the empty member
/// of every key (ADR-027 PS-8).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ScComponent;

impl Encode for ScComponent {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("entries")?;
        writer.begin_array()?;
        writer.end_array()?;
        writer.name("type")?;
        writer.string("map")?;
        writer.end_object()
    }
}

impl MemoryModel for Sc {
    type Component = ScComponent;

    #[implements("FR-120-AC-42", "FR-1051-AC-43")]
    fn write_component_into<S: Sink + ?Sized>(
        &self,
        component: &Self::Component,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        borrowed::finish_native(component.encode_into(writer), None, identity)
    }

    fn initial(&self) -> ScComponent {
        ScComponent
    }

    /// The model state itself.
    fn observe<'s>(
        &self,
        _component: &ScComponent,
        _thread: &ThreadPath,
        model: &'s ModelSimState,
    ) -> Cow<'s, ModelSimState> {
        Cow::Borrowed(model)
    }

    /// In place: the post-state is the state.
    fn write(
        &self,
        _component: &ScComponent,
        _thread: &ThreadPath,
        _access: &Access<'_>,
        _read: Option<ReadChoice>,
        _pre: &ModelSimState,
        post: ModelSimState,
    ) -> Vec<Chosen<ScComponent>> {
        Chosen::only(Written::Applied(Box::new(post), ScComponent))
    }

    /// None.
    fn internal_steps(
        &self,
        _component: &ScComponent,
        _model: &ModelSimState,
    ) -> Vec<MemoryStep<ScComponent>> {
        Vec::new()
    }

    /// Always true.
    fn gate(&self, _component: &ScComponent, _thread: &ThreadPath, _step: GatedStep) -> bool {
        true
    }

    /// Nothing changes.
    fn split(
        &self,
        _component: &ScComponent,
        _parent: &ThreadPath,
        _branches: &[ThreadPath],
        _model: MemoryModelName,
        _shared: &[SharedCell<'_>],
        _state: &ModelSimState,
    ) -> ScComponent {
        ScComponent
    }

    /// Nothing changes.
    fn merge(
        &self,
        _component: &ScComponent,
        _parent: &ThreadPath,
        _branches: &[ThreadPath],
    ) -> ScComponent {
        ScComponent
    }

    /// The model state itself.
    fn atom_values<'s>(
        &self,
        _component: &ScComponent,
        model: &'s ModelSimState,
    ) -> Cow<'s, ModelSimState> {
        Cow::Borrowed(model)
    }

    /// None.
    fn fairness(&self, _branches: &[MemoryBranch]) -> Vec<ProtocolFairness> {
        Vec::new()
    }

    /// Nothing: `sc` names no memory location and has no memory step.
    fn footprint(
        &self,
        _component: &ScComponent,
        _thread: &ThreadPath,
        step: FootprintStep<'_>,
        _shared: &BTreeSet<Location>,
        _footprint: &mut Footprint,
    ) -> bool {
        !matches!(step, FootprintStep::Memory { .. })
    }
}

impl IdentityProjection for MemoryStepId {
    const TAG: Option<&'static str> = Some("memory-step");

    #[implements("FR-941-AC-10")]
    fn fields<'a, E>(
        &'a self,
        emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        super::identity::shape::emit_fields(
            &super::identity::shape::MEMORY,
            [
                Some(IdentityValue::Text(self.model.label())),
                Some(IdentityValue::Text(self.step)),
                Some(IdentityValue::Thread(&self.thread)),
            ],
            emit,
        )
    }
}

impl Encode for MemoryStepId {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        write_projected(self, writer)
    }
}

impl IdentityProjection for MemoryChoice {
    const TAG: Option<&'static str> = None;

    #[implements("FR-941-AC-10")]
    fn fields<'a, E>(
        &'a self,
        emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        super::identity::shape::emit_fields(
            &super::identity::shape::CHOICE,
            [
                self.read_depth.map(IdentityValue::Ordinal),
                self.slot_depth.map(IdentityValue::Ordinal),
            ],
            emit,
        )
    }
}

impl Encode for MemoryChoice {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        write_projected(self, writer)
    }
}

impl Sc {
    /// The selected Sc component is an inline marker with no dynamic owner.
    #[implements("FR-895-AC-59")]
    pub(super) fn admit_prefix_ownership(
        &self,
        scope: &crate::simulation::model::OwnershipScope<'_>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        scope.visit()
    }
}
