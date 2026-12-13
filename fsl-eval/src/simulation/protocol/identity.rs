// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-425, FR-426 and FR-429's typed canonical forms (ADR-027 PS-2,
//! TS-2, PD-4): thread paths, rest points, protocol transition identities
//! and blocked threads.
//!
//! A node is named by its static declaration path: the names of the `run`
//! tree's controls from the root down to it, joined by `/`, or the
//! `finish` node's own name.

use filament_canonical::{Encode, Error, Sink, Writer};
use filament_exact::ObjectReference;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::protocol::AccessOrdering;
use ix_trace_rs::implements;

use super::memory::{MemoryChoice, MemoryStepId};
use super::race::{AccessRecord, DataRace};
use crate::simulation::model::encode::{reference_enc, Enc, EncOwnership, EncodeAdmission};

// The retained tree and the borrowed writer consume this one field projection.
// These private events borrow existing identities; they carry no runtime state.
pub(super) trait IdentityProjection {
    const TAG: Option<&'static str>;

    fn fields<'a, E>(
        &'a self,
        emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E>;
}

#[derive(Clone, Copy)]
pub(super) enum IdentityValue<'a> {
    Null,
    Text(&'a str),
    Ordinal(u64),
    Tree(&'a Enc),
    Trees(&'a [Enc]),
    Reference(&'a ObjectReference),
    Thread(&'a ThreadPath),
    Steps(&'a [PathStep]),
    Message(&'a MessageOccurrence),
    Delivery(&'a DeliveryIdentity),
    Effect(&'a BusinessEffectOccurrence),
    Registration(&'a RegistrationKey),
    RegistrationParts(&'a str, &'a ThreadPath, u64),
    Rest(RestKind, Option<&'a str>),
    Memory(&'a MemoryStepId),
    Choice(&'a MemoryChoice),
    Channel(&'a str, u64),
    Recommendation(&'a ProtocolTransition),
    Entries(&'a [SendOutcome], &'a [Option<Enc>]),
    Unsupported(&'static str),
}

pub(super) fn projected_enc(value: &impl IdentityProjection) -> Enc {
    let mut fields = Vec::new();
    let result: Result<(), std::convert::Infallible> = value.fields(|name, value| {
        fields.push((name, value.retained()));
        Ok(())
    });
    match result {
        Ok(()) => {}
        Err(never) => match never {},
    }
    // The tag is part of the same projection, shared by both destinations.
    match projection_tag(value) {
        Some(tag) => Enc::tagged(tag, fields),
        None => Enc::Object(fields),
    }
}

fn projection_tag<P: IdentityProjection>(_: &P) -> Option<&'static str> {
    P::TAG
}

pub(super) fn write_projected<S: Sink + ?Sized>(
    value: &impl IdentityProjection,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    write_projected_admitted(value, writer, &mut EncodeAdmission::Legacy)
}

fn write_projected_admitted<S: Sink + ?Sized>(
    value: &impl IdentityProjection,
    writer: &mut Writer<'_, S>,
    admission: &mut EncodeAdmission<'_>,
) -> Result<(), Error> {
    writer.begin_object()?;
    if let Some(tag) = projection_tag(value) {
        writer.name("type")?;
        writer.string(tag)?;
    }
    value.fields(|name, value| {
        writer.name(name)?;
        value.write_admitted(writer, admission)
    })?;
    writer.end_object()
}

impl IdentityValue<'_> {
    pub(super) fn retained(self) -> Enc {
        match self {
            Self::Null => Enc::Null,
            Self::Text(text) => Enc::text(text),
            Self::Ordinal(value) => Enc::text(value.to_string()),
            Self::Tree(tree) => tree.clone(),
            Self::Trees(trees) => Enc::Array(trees.to_vec()),
            Self::Reference(reference) => reference_enc(reference),
            Self::Thread(value) => value.enc(),
            Self::Steps(steps) => Enc::Array(steps.iter().map(PathStep::enc).collect()),
            Self::Message(value) => value.enc(),
            Self::Delivery(value) => value.enc(),
            Self::Effect(value) => value.enc(),
            Self::Registration(value) => value.enc(),
            Self::RegistrationParts(template, thread, ordinal) => {
                projected_enc(&RegistrationIdentity {
                    template,
                    thread,
                    ordinal,
                })
            }
            Self::Rest(kind, node) => projected_enc(&RestIdentity { kind, node }),
            Self::Memory(value) => value.enc(),
            Self::Choice(value) => value.enc(),
            Self::Channel(name, instance) => projected_enc(&ChannelIdentity { name, instance }),
            Self::Recommendation(value) => projected_enc(&RecommendationIdentity(value)),
            Self::Entries(outcomes, displacements) => Enc::Array(
                outcomes
                    .iter()
                    .zip(displacements)
                    .map(|(outcome, displaced)| {
                        projected_enc(&SendEntryIdentity {
                            outcome: *outcome,
                            displaced: displaced.as_ref(),
                        })
                    })
                    .collect(),
            ),
            Self::Unsupported(reason) => Enc::Unencodable(reason),
        }
    }

    pub(super) fn write_funded<S: Sink + ?Sized>(
        self,
        writer: &mut Writer<'_, S>,
        reject: &mut dyn FnMut(&'static str) -> Error,
    ) -> Result<(), Error> {
        self.write_admitted(writer, &mut EncodeAdmission::Funded(reject))
    }
    fn write_admitted<S: Sink + ?Sized>(
        self,
        writer: &mut Writer<'_, S>,
        admission: &mut EncodeAdmission<'_>,
    ) -> Result<(), Error> {
        match self {
            Self::Null => writer.null(),
            Self::Text(text) => writer.string(text),
            Self::Ordinal(mut value) => {
                // Protocol ordinals are decimal strings. Their maximum width
                // is fixed by u64, so projecting one needs no heap scratch.
                let mut digits = [0u8; 20];
                let mut start = digits.len();
                loop {
                    start -= 1;
                    digits[start] = b'0' + (value % 10) as u8;
                    value /= 10;
                    if value == 0 {
                        break;
                    }
                }
                let text = std::str::from_utf8(&digits[start..])
                    .map_err(|_| Error::Serialize("decimal digits are UTF-8".into()))?;
                writer.string(text)
            }
            Self::Tree(tree) => tree.encode_admitted(writer, admission),
            Self::Trees(trees) => {
                writer.begin_array()?;
                for tree in trees {
                    tree.encode_admitted(writer, admission)?;
                }
                writer.end_array()
            }
            Self::Reference(reference) => {
                crate::simulation::model::encode::write_reference(reference, writer)
            }
            Self::Thread(value) => write_projected_admitted(value, writer, admission),
            Self::Steps(steps) => {
                writer.begin_array()?;
                for step in steps {
                    write_projected_admitted(step, writer, admission)?;
                }
                writer.end_array()
            }
            Self::Message(value) => write_projected_admitted(value, writer, admission),
            Self::Delivery(value) => write_projected_admitted(value, writer, admission),
            Self::Effect(value) => write_projected_admitted(value, writer, admission),
            Self::Registration(value) => write_projected_admitted(value, writer, admission),
            Self::RegistrationParts(template, thread, ordinal) => write_projected_admitted(
                &RegistrationIdentity {
                    template,
                    thread,
                    ordinal,
                },
                writer,
                admission,
            ),
            Self::Rest(kind, node) => {
                write_projected_admitted(&RestIdentity { kind, node }, writer, admission)
            }
            Self::Memory(value) => write_projected_admitted(value, writer, admission),
            Self::Choice(value) => write_projected_admitted(value, writer, admission),
            Self::Channel(name, instance) => {
                write_projected_admitted(&ChannelIdentity { name, instance }, writer, admission)
            }
            Self::Recommendation(value) => {
                write_projected_admitted(&RecommendationIdentity(value), writer, admission)
            }
            Self::Entries(outcomes, displacements) => {
                writer.begin_array()?;
                for (outcome, displaced) in outcomes.iter().zip(displacements) {
                    write_projected_admitted(
                        &SendEntryIdentity {
                            outcome: *outcome,
                            displaced: displaced.as_ref(),
                        },
                        writer,
                        admission,
                    )?;
                }
                writer.end_array()
            }
            Self::Unsupported(reason) => match admission {
                EncodeAdmission::Legacy => Enc::Unencodable(reason).encode_into(writer),
                EncodeAdmission::Funded(reject) => Err(reject(reason)),
            },
        }
    }
}

fn encoded(value: Option<&Enc>) -> IdentityValue<'_> {
    value.map_or(IdentityValue::Null, IdentityValue::Tree)
}

struct ChannelIdentity<'a> {
    name: &'a str,
    instance: u64,
}

impl IdentityProjection for ChannelIdentity<'_> {
    const TAG: Option<&'static str> = Some("channel");
    fn fields<'a, E>(
        &'a self,
        mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        emit("name", IdentityValue::Text(self.name))?;
        emit("instance", IdentityValue::Ordinal(self.instance))
    }
}

struct SendEntryIdentity<'a> {
    outcome: SendOutcome,
    displaced: Option<&'a Enc>,
}

impl IdentityProjection for SendEntryIdentity<'_> {
    const TAG: Option<&'static str> = None;
    fn fields<'a, E>(
        &'a self,
        mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        emit("outcome", IdentityValue::Text(self.outcome.text()))?;
        emit("displaced", encoded(self.displaced))
    }
}

struct RecommendationIdentity<'a>(&'a ProtocolTransition);

impl IdentityProjection for RecommendationIdentity<'_> {
    const TAG: Option<&'static str> = Some("protocol-recommendation");
    fn fields<'a, E>(
        &'a self,
        mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        if let Members::Recommendation {
            role,
            operation,
            receiver,
            arguments,
        } = &self.0.members
        {
            emit(
                "node",
                IdentityValue::Text(self.0.node.as_deref().unwrap_or_default()),
            )?;
            emit("role", IdentityValue::Text(role))?;
            emit(
                "instance",
                self.0.thread.as_ref().map_or(
                    IdentityValue::Unsupported("a-recommendation-has-a-thread"),
                    |thread| IdentityValue::Ordinal(thread.instance),
                ),
            )?;
            emit("operation", IdentityValue::Text(operation))?;
            emit("receiver", IdentityValue::Tree(receiver))?;
            emit("arguments", IdentityValue::Trees(arguments))?;
            if let Some(actor) = &self.0.actor {
                emit("actor", IdentityValue::Reference(&actor.object))?;
            }
        }
        Ok(())
    }
}

/// One step of a thread's path (FSpec FR-425): for a branch thread, the
/// `parallel` that forked it, its branch label and the parallel instance's
/// ordinal; for a compensation thread, its template and its ordinal
/// (ADR-027 PS-2).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum PathStep {
    /// A branch thread's step.
    Branch {
        /// The `parallel` node's static declaration path.
        node: String,
        /// The branch label.
        branch: String,
        /// The ordinal (ADR-027 PS-2).
        ordinal: u64,
    },
    /// A compensation thread's step (ADR-027 CP-3).
    Compensation {
        /// The template's qualified name.
        template: String,
        /// The ordinal (ADR-027 PS-2).
        ordinal: u64,
    },
}

impl PathStep {
    /// A branch step's `parallel` node; `None` for a compensation step.
    pub fn node(&self) -> Option<&str> {
        match self {
            Self::Branch { node, .. } => Some(node),
            Self::Compensation { .. } => None,
        }
    }

    /// A branch step's label; `None` for a compensation step.
    pub fn branch(&self) -> Option<&str> {
        match self {
            Self::Branch { branch, .. } => Some(branch),
            Self::Compensation { .. } => None,
        }
    }

    /// A compensation step's template; `None` for a branch step.
    pub fn template(&self) -> Option<&str> {
        match self {
            Self::Compensation { template, .. } => Some(template),
            Self::Branch { .. } => None,
        }
    }

    /// The step's ordinal.
    pub fn ordinal(&self) -> u64 {
        match self {
            Self::Branch { ordinal, .. } | Self::Compensation { ordinal, .. } => *ordinal,
        }
    }

    /// The bytes of the names the step holds.
    pub fn text_len(&self) -> usize {
        match self {
            Self::Branch { node, branch, .. } => node.len().saturating_add(branch.len()),
            Self::Compensation { template, .. } => template.len(),
        }
    }

    pub(crate) fn enc(&self) -> Enc {
        projected_enc(self)
    }
}

/// A thread's path (ADR-027 PS-2): its protocol instance's ordinal, then
/// one [`PathStep`] per `parallel` above it, outermost first, or, for a
/// compensation thread, its one compensation step.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ThreadPath {
    /// The protocol instance's ordinal.
    pub instance: u64,
    /// The steps, outermost first.
    pub steps: Vec<PathStep>,
}

impl ThreadPath {
    /// The root thread of instance `instance`.
    pub fn root(instance: u64) -> Self {
        Self {
            instance,
            steps: Vec::new(),
        }
    }

    /// The branch thread `branch` of the parallel instance `ordinal` of
    /// `node` forked by this thread.
    pub fn child(&self, node: &str, branch: &str, ordinal: u64) -> Self {
        let mut steps = self.steps.clone();
        steps.push(PathStep::Branch {
            node: node.to_owned(),
            branch: branch.to_owned(),
            ordinal,
        });
        Self {
            instance: self.instance,
            steps,
        }
    }

    /// The compensation thread of template `template` with ordinal
    /// `ordinal` of protocol instance `instance` (ADR-027 PS-2, CP-3).
    pub fn compensation(instance: u64, template: &str, ordinal: u64) -> Self {
        Self {
            instance,
            steps: vec![PathStep::Compensation {
                template: template.to_owned(),
                ordinal,
            }],
        }
    }

    /// The thread that forked this one; `None` for a root thread.
    pub fn parent(&self) -> Option<Self> {
        let (_, rest) = self.steps.split_last()?;
        Some(Self {
            instance: self.instance,
            steps: rest.to_vec(),
        })
    }

    /// Whether this path is `other` or one of its ancestors.
    pub fn is_prefix_of(&self, other: &Self) -> bool {
        self.instance == other.instance && other.steps.starts_with(&self.steps)
    }

    pub(crate) fn enc(&self) -> Enc {
        projected_enc(self)
    }
}

/// The occurrence that created one protocol message (FSpec FR-051 and FR-894).
///
/// Payload is deliberately absent: two sends of equal records remain distinct
/// when they occur at different positions in a thread.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct MessageOccurrence {
    instance: u64,
    node: String,
    path: ThreadPath,
    ordinal: u64,
}

impl MessageOccurrence {
    pub(crate) fn new(instance: u64, node: String, path: ThreadPath, ordinal: u64) -> Self {
        Self {
            instance,
            node,
            path,
            ordinal,
        }
    }

    /// The protocol instance that sent this message.
    pub fn instance(&self) -> u64 {
        self.instance
    }

    /// The send node's static declaration path.
    pub fn node(&self) -> &str {
        &self.node
    }

    /// The sending thread's path.
    pub fn path(&self) -> &ThreadPath {
        &self.path
    }

    /// This send node's occurrence ordinal on `path`.
    pub fn ordinal(&self) -> u64 {
        self.ordinal
    }

    pub(crate) fn with_ordinal(&self, ordinal: u64) -> Self {
        Self {
            instance: self.instance,
            node: self.node.clone(),
            path: self.path.clone(),
            ordinal,
        }
    }

    pub(crate) fn enc(&self) -> Enc {
        projected_enc(self)
    }
}

/// One copy of a message in a channel's delivery history (FSpec FR-058 and
/// FR-894). A duplicate delivery has the same message and a fresh index.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct DeliveryIdentity {
    message: MessageOccurrence,
    index: u64,
}

impl DeliveryIdentity {
    pub(crate) fn new(message: MessageOccurrence, index: u64) -> Self {
        Self { message, index }
    }

    /// The message occurrence this delivery copies.
    pub fn message(&self) -> &MessageOccurrence {
        &self.message
    }

    /// The delivery index; the original is zero.
    pub fn index(&self) -> u64 {
        self.index
    }

    pub(crate) fn enc(&self) -> Enc {
        projected_enc(self)
    }
}

/// The occurrence that established one business effect (FSpec FR-226 and
/// FR-894). Payload values do not participate in this key.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct BusinessEffectOccurrence {
    instance: u64,
    node: String,
    path: ThreadPath,
    ordinal: u64,
}

impl BusinessEffectOccurrence {
    #[implements("FR-1048-AC-2")]
    pub(crate) fn new(instance: u64, node: String, path: ThreadPath, ordinal: u64) -> Self {
        Self {
            instance,
            node,
            path,
            ordinal,
        }
    }

    /// The protocol instance that established this effect.
    pub fn instance(&self) -> u64 {
        self.instance
    }

    /// The effect node's static declaration path.
    #[implements("FR-1048-AC-2")]
    pub fn node(&self) -> &str {
        &self.node
    }

    /// The thread's path at the effect occurrence.
    pub fn path(&self) -> &ThreadPath {
        &self.path
    }

    /// This effect node's occurrence ordinal on `path`.
    pub fn ordinal(&self) -> u64 {
        self.ordinal
    }

    #[implements("FR-1048-AC-2")]
    pub(crate) fn enc(&self) -> Enc {
        projected_enc(self)
    }
}

impl Encode for ThreadPath {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        write_projected(self, writer)
    }
}

impl Encode for MessageOccurrence {
    #[implements("FR-338-AC-27")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        write_projected(self, writer)
    }
}

impl Encode for DeliveryIdentity {
    #[implements("FR-338-AC-27")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        write_projected(self, writer)
    }
}

impl Encode for BusinessEffectOccurrence {
    #[implements("FR-338-AC-27")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        write_projected(self, writer)
    }
}

/// What a thread rests at (FSpec FR-425 `<rest>`).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum RestKind {
    /// An event node, the `finish` node, or a compensation thread's
    /// compensation attempt, named by its template.
    Node,
    /// A `parallel` waiting to fork.
    Fork,
    /// The join of a `parallel` the thread forked.
    Join,
    /// A compensation thread's retry point (ADR-027 CP-3).
    RetryPoint,
    /// The end of a branch body.
    End,
}

impl RestKind {
    pub(super) fn text(self) -> &'static str {
        match self {
            Self::Node => "node",
            Self::Fork => "fork",
            Self::Join => "join",
            Self::RetryPoint => "retry-point",
            Self::End => "end",
        }
    }
}

/// A thread's rest point (ADR-027 PS-3): its kind and node, none for
/// `end`.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RestPoint {
    /// The kind.
    pub kind: RestKind,
    /// The node's static declaration path; `None` only for `end`.
    pub node: Option<String>,
}

impl RestPoint {
    pub(crate) fn enc(&self) -> Enc {
        IdentityValue::Rest(self.kind, self.node.as_deref()).retained()
    }
}

/// The kind of a protocol step (FSpec FR-426 `step`).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum StepKind {
    /// ST-1.
    Attempt,
    /// FR-206: a side-effect-free recommendation of an operation call.
    Recommend,
    /// ST-2: a domain `event` or `commit`.
    Event,
    /// ST-3.
    Send,
    /// ST-4.
    Receive,
    /// ST-5: a copy of a queued entry.
    Duplicate,
    /// ST-5: the loss of a queued entry.
    Lose,
    /// ST-6.
    Fork,
    /// ST-7.
    Join,
    /// ST-8.
    Timeout,
    /// ST-9.
    Finish,
    /// ST-10: a step of the memory model.
    Memory,
    /// SE-5: a `fence`.
    Fence,
    /// ST-11: a compensation attempt.
    CAttempt,
    /// ST-12: the end of a compensation thread.
    CEnd,
    /// ST-16: a compensation attempt that did not apply its operation.
    CFail,
    /// ST-17: a compensation attempt that timed out.
    CTimeout,
    /// ST-18: a compensation window expired.
    CExpire,
    /// ST-13: the start of a protocol instance by a trigger record.
    Activate,
    /// ST-14: an object becomes an instance of a replicated role.
    Spawn,
    /// ST-15: an instance of a replicated role retires.
    Retire,
}

/// The typed operation call carried by a protocol recommendation. Receiver
/// and arguments are canonical JSON values; they are descriptive data and
/// do not represent an applied model transition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolRecommendation {
    /// The recommendation control's static declaration path.
    pub node: String,
    /// The role named by the recommendation.
    pub role: String,
    /// The protocol instance ordinal.
    pub instance: u64,
    /// The acting object's canonical reference, for a replicated role only.
    pub actor: Option<String>,
    /// The operation's qualified identity.
    pub operation: String,
    /// The receiver's canonical JSON value.
    pub receiver: String,
    /// The argument values' canonical JSON encodings, in parameter order.
    pub arguments: Vec<String>,
}

impl StepKind {
    /// Whether a step of this kind counts for interval distance (ADR-027
    /// PB-3, FSpec FR-431): an operation (`attempt`, `cattempt`), an event
    /// (`event`, and `activate` for a trigger occurrence), a `send` or a
    /// `receive`. Every other step, `spawn`, `retire`, a `fence` and a memory
    /// step (a `flush` or a release/acquire choice) included, moves the
    /// position and not the distance. Failed and timed-out compensation
    /// attempts count as attempts too.
    pub const fn counts(self) -> bool {
        match self {
            Self::Attempt
            | Self::Recommend
            | Self::CAttempt
            | Self::CFail
            | Self::CTimeout
            | Self::Event
            | Self::Activate
            | Self::Send
            | Self::Receive => true,
            Self::Duplicate
            | Self::Lose
            | Self::Fork
            | Self::Join
            | Self::Timeout
            | Self::Finish
            | Self::Memory
            | Self::Fence
            | Self::CEnd
            | Self::CExpire
            | Self::Spawn
            | Self::Retire => false,
        }
    }

    fn text(self) -> &'static str {
        match self {
            Self::Attempt => "attempt",
            Self::Recommend => "recommend",
            Self::Event => "event",
            Self::Send => "send",
            Self::Receive => "receive",
            Self::Duplicate => "duplicate",
            Self::Lose => "lose",
            Self::Fork => "fork",
            Self::Join => "join",
            Self::Timeout => "timeout",
            Self::Finish => "finish",
            Self::Memory => "memory",
            Self::Fence => "fence",
            Self::CAttempt => "cattempt",
            Self::CEnd => "cend",
            Self::CFail => "cfail",
            Self::CTimeout => "ctimeout",
            Self::CExpire => "cexpire",
            Self::Activate => "activate",
            Self::Spawn => "spawn",
            Self::Retire => "retire",
        }
    }
}

/// The members a step's identity carries beside its kind.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Members {
    /// `operation`, `receiver` and `arguments`, with the FR-120 identity of
    /// the application they name.
    Attempt {
        application: ModelTransition,
        operation: String,
        receiver: Enc,
        arguments: Vec<Enc>,
        /// `memory_choice`: the message or slot the memory model chose.
        choice: Option<MemoryChoice>,
    },
    /// A side-effect-free protocol recommendation, carrying the candidate
    /// call without applying it to the model.
    Recommendation {
        role: String,
        operation: String,
        receiver: Enc,
        arguments: Vec<Enc>,
    },
    /// No further member.
    Control,
    /// `record`: the bound record or payload.
    Record {
        record: Enc,
        recovery_summary: Option<String>,
    },
    /// `channel` and `entry`, with the channel's qualified name and its
    /// protocol instance's ordinal that `channel` encodes.
    Channel {
        name: String,
        instance: u64,
        entry: Enc,
    },
    /// `memory_step`, the typed identity its memory model gives.
    Memory { identity: MemoryStepId },
    /// `ordering`: a `fence`'s ordering (FSpec FR-426).
    Fence { ordering: AccessOrdering },
    /// A `cattempt`'s `operation`, `receiver` and `arguments`, with the
    /// FR-120 identity of the application, its `template` and
    /// `registration`, and its attempt `record` (ST-11).
    CAttempt {
        application: ModelTransition,
        operation: String,
        receiver: Enc,
        arguments: Vec<Enc>,
        record: Enc,
        template: String,
        registration: RegistrationKey,
    },
    /// A `cend`'s `template`, `registration`, and recovery `record` when its
    /// predicate reads the recovery binder.
    CEnd {
        template: String,
        registration: RegistrationKey,
        record: Option<Enc>,
    },
    /// A failed or timed-out attempt, with its dispatched application and
    /// bound attempt record.
    COutcome {
        application: ModelTransition,
        operation: String,
        receiver: Enc,
        arguments: Vec<Enc>,
        record: Enc,
        template: String,
        registration: RegistrationKey,
    },
    /// A `spawn` or `retire`: the `role`, the `object`'s reference and the
    /// `instance` ordinal of the protocol instance that owns the role
    /// instance.
    Role {
        role: String,
        object: ObjectReference,
        instance: u64,
    },
}

/// The instance of a replicated role that takes a step `by` the role
/// (ADR-027 RR-2, TS-2): the role, which a claim names (FT-5), and the
/// instance's object reference, which the identity's `actor` member is.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Actor {
    /// The replicated role.
    pub role: String,
    /// The acting instance's object.
    pub object: ObjectReference,
}

/// A compensation registration's key (ADR-027 CP-1, FSpec FR-425): its
/// template's qualified name, the path of the thread whose effect step
/// registered it, and its ordinal. Its canonical form is
/// `{"type":"registration","template","thread","ordinal"}`.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RegistrationKey {
    /// The template's qualified name.
    pub template: String,
    /// The thread whose forward effect registered it.
    pub thread: ThreadPath,
    /// The ordinal (ADR-027 CP-1).
    pub ordinal: u64,
}

impl RegistrationKey {
    pub(crate) fn enc(&self) -> Enc {
        projected_enc(self)
    }
}

/// What a `send` did with its entry (ADR-027 ST-3, FSpec FR-170).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SendOutcome {
    /// Appended, displacing a queued entry or not.
    Accepted,
    /// Refused at capacity under `overflow reject`.
    Rejected,
    /// Dropped at capacity under `overflow loss new`.
    Lost,
}

impl SendOutcome {
    fn text(self) -> &'static str {
        match self {
            Self::Accepted => "accepted",
            Self::Rejected => "rejected",
            Self::Lost => "lost",
        }
    }
}

/// The queued entries a channel-moving step touched, each by the canonical
/// bytes of its queue-entry encoding (ADR-027 PS-7), which name its send node,
/// its sending thread and its payload: the entry a `send` appended, a
/// `receive` took, a `duplicate` copied or a `lose` dropped, and the entry a
/// `send` displaced. Equal entries are interchangeable except in the memory
/// view they carry, so the entry a step touched is named by its queue, its
/// bytes and its place among the queue's entries of equal bytes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QueueFlow {
    /// The queue's FIFO key bytes; `None` for an `unordered` channel's queue.
    pub key: Option<Vec<u8>>,
    /// Whether the queue is a sequence in send order though it has no FIFO
    /// key: an `unordered` channel whose overflow loses its `head` or `tail`
    /// (PS-7).
    pub send_ordered: bool,
    /// The entry the step appended, took, copied or dropped.
    pub entry: Vec<u8>,
    /// How many entries of the same bytes were ahead of the entry in its
    /// queue; 0 for an appended entry.
    pub before: usize,
    /// The queued entry a `send` displaced at capacity, and how many entries
    /// of the same bytes were queued before it.
    pub displaced: Option<(Vec<u8>, usize)>,
}

/// A `send` step's send record (ADR-027 ST-3), the step's result: carried
/// by the step (PX-1), and neither a binder value, nor part of the state
/// key, nor part of the transition identity. An ordinary send carries scalar
/// `outcome` and `displaced` fields; an interval send records those fields
/// for each attempted entry in its `entries` array.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SendRecord {
    channel: String,
    payload: Enc,
    outcome: SendOutcome,
    displaced: Option<Enc>,
    interval: Option<IntervalSend>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct IntervalSend {
    count: u64,
    outcomes: Vec<SendOutcome>,
    displacements: Vec<Option<Enc>>,
    pending: u64,
}

impl SendRecord {
    /// The record of a send on `channel` of `payload`, with its `outcome`
    /// and the queued entry it `displaced`.
    pub(crate) fn new(
        channel: String,
        payload: Enc,
        outcome: SendOutcome,
        displaced: Option<Enc>,
    ) -> Self {
        Self {
            channel,
            payload,
            outcome,
            displaced,
            interval: None,
        }
    }

    /// The record of one interval send step: `count` entries were requested,
    /// `entries` records each attempted append, and `pending` remains blocked.
    pub(crate) fn interval(
        channel: String,
        payload: Enc,
        count: u64,
        entries: Vec<SendOutcome>,
        entry_displacements: Vec<Option<Enc>>,
        pending: u64,
        displaced: Option<Enc>,
    ) -> Self {
        let outcome = entries.first().copied().unwrap_or(SendOutcome::Accepted);
        Self {
            channel,
            payload,
            outcome,
            displaced,
            interval: Some(IntervalSend {
                count,
                outcomes: entries,
                displacements: entry_displacements,
                pending,
            }),
        }
    }

    /// The channel's qualified name (PS-7).
    pub fn channel(&self) -> &str {
        &self.channel
    }

    /// What the send did with its entry.
    pub fn outcome(&self) -> SendOutcome {
        self.outcome
    }

    /// The count requested by this interval send step, when this is one.
    pub fn count(&self) -> Option<u64> {
        self.interval.as_ref().map(|interval| interval.count)
    }

    /// The outcome of each attempted interval entry, in send order.
    pub fn entries(&self) -> Option<&[SendOutcome]> {
        self.interval
            .as_ref()
            .map(|interval| interval.outcomes.as_slice())
    }

    /// The entries still pending behind a blocking full queue.
    pub fn pending(&self) -> Option<u64> {
        self.interval.as_ref().map(|interval| interval.pending)
    }

    /// This record with `outcome` in place of its own, as a changed
    /// counterexample may record it (FR-217-AC-5).
    #[cfg(any(test, feature = "test-support"))]
    pub fn with_outcome(mut self, outcome: SendOutcome) -> Self {
        self.outcome = outcome;
        self
    }
}

impl Encode for SendRecord {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        write_projected(self, writer)
    }
}

/// How a step took an entry of one send node off a channel's queue, as
/// ADR-027 PD-4's `Displaced` cause reads the reported prefix.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Removal {
    /// A `receive` took it.
    Received,
    /// A loss dropped it: a `lose` step, an overflow loss selector that
    /// displaced it, or a `lost` send of it.
    Lost,
}

/// One entry a step removed from, or dropped on, a channel of a protocol
/// instance (PD-4).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct QueueEvent {
    /// The channel's qualified name.
    pub(crate) channel: String,
    /// The protocol instance's ordinal.
    pub(crate) instance: u64,
    /// The static declaration path of the entry's send node.
    pub(crate) send: String,
    /// How it was removed.
    pub(crate) removal: Removal,
}

/// A step's post-state memory component in FSpec FR-181's typed canonical
/// form, as its JCS text (ADR-025 MK-1, FR-227): under `tso`, every store
/// buffer. It is data for the reader and for replay, which recomputes it;
/// the post-state key already binds it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CarriedComponent(String);

impl CarriedComponent {
    /// The canonical form of `component`.
    pub(crate) fn of(component: &impl Encode) -> Result<Self, super::ProtocolRefusal> {
        String::from_utf8(super::steps::jcs(component)?)
            .map(Self)
            .map_err(|_| super::ProtocolRefusal::fault("jcs-is-utf-8"))
    }

    /// The canonical memory component under the operation's identity allowance.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(crate) fn of_with_identity(
        component: &impl Encode,
        identity: IdentityLimits,
    ) -> Result<Self, fsl_foundation::diagnostic::EncodingRefusal> {
        String::from_utf8(super::steps::jcs_with_identity(component, identity)?)
            .map(Self)
            .map_err(|_| fsl_foundation::diagnostic::EncodingRefusal::NoEncoding("jcs-is-utf-8".to_owned()))
    }

    /// A component given as its canonical text, as a counterexample from
    /// outside may carry one; replay compares it with the recomputed one.
    #[cfg(any(test, feature = "test-support"))]
    pub fn from_text(text: impl Into<String>) -> Self {
        Self(text.into())
    }

    /// Its JCS text.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// The anchor a step's position is observed with (ADR-027 PB-2, ADR-025
/// MS-2).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PositionAnchor<'a> {
    /// An `attempt` or `cattempt`: its operation's anchor, by the operation's qualified
    /// name (ADR-018 SM-3).
    Operation(&'a str),
    /// Every other protocol step: the `protocol` anchor naming its kind and
    /// its node, or, for a `duplicate` or `lose`, its channel.
    Protocol {
        /// The step kind.
        step: StepKind,
        /// The node's static declaration path; `None` for a channel step.
        node: Option<&'a str>,
        /// A channel step's channel, by its qualified name.
        channel: Option<&'a str>,
    },
    /// A memory step, such as `flush(b)`: the `memory` anchor naming the
    /// step.
    Memory(&'a MemoryStepId),
}

/// A protocol step's typed canonical transition identity (ADR-027 TS-2,
/// FSpec FR-426): `{"type":"protocol-transition","step":<kind>,...}` with
/// exactly the members its kind lists. A `send` step also carries its send
/// record (PX-1), a step that took an entry off a queue the removal PD-4
/// reads, and a step over a subject with a weak `parallel` its post-state's
/// memory component (ADR-025 MK-1); none is part of the identity, so two
/// transitions are equal when their identities are.
#[derive(Clone, Debug)]
pub struct ProtocolTransition {
    kind: StepKind,
    thread: Option<ThreadPath>,
    node: Option<String>,
    members: Members,
    binder_record: Option<filament_exact::Value>,
    removed: Option<QueueEvent>,
    send_record: Option<SendRecord>,
    memory: Option<CarriedComponent>,
    actor: Option<Actor>,
    visibility_reads: Vec<VisibilityRead>,
    accesses: Vec<AccessRecord>,
    race: Option<DataRace>,
    children: Vec<ThreadPath>,
    flow: Option<QueueFlow>,
    message: Option<MessageOccurrence>,
    delivery: Option<DeliveryIdentity>,
    business_effect: Option<BusinessEffectOccurrence>,
    /// The ordinal of the instance an `activate` step starts. Reporting
    /// metadata, outside the identity (QSL-4251).
    started: Option<u64>,
}

/// Resolver metadata for a shared RA load. It is deliberately outside the
/// transition identity: visibility fairness resolves this execution detail
/// into a Streett pair after transition identities have been assigned.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct VisibilityRead {
    /// The loading thread's canonical identity bytes.
    pub thread: Vec<u8>,
    /// The loaded location's canonical identity bytes.
    pub location: Vec<u8>,
    /// Whether the load read the location's mo-last message (depth 0).
    pub fresh: bool,
}

impl ProtocolTransition {
    /// Compare cycle edges without treating an unread business-effect
    /// ordinal as part of the edge identity. The concrete candidate returned
    /// by cycle lifting still carries its original occurrence.
    #[implements("FR-205-AC-16")]
    pub(super) fn same_cycle_edge(&self, other: &Self) -> bool {
        let left = self.clone();
        let mut right = other.clone();
        if let (Some(left_effect), Some(right_effect)) =
            (&left.business_effect, &right.business_effect)
        {
            if left_effect.instance == right_effect.instance
                && left_effect.node == right_effect.node
                && left_effect.path == right_effect.path
            {
                if let Some(right_effect) = &mut right.business_effect {
                    right_effect.ordinal = left_effect.ordinal;
                }
            }
        }
        left == right
    }

    /// Map message and delivery labels in an identity; reporting metadata stays concrete.
    pub(super) fn relabel_cycle_labels(
        &self,
        entries: &[(Enc, Enc)],
        mut relabel_message: impl FnMut(&MessageOccurrence) -> MessageOccurrence,
        mut relabel_delivery: impl FnMut(&DeliveryIdentity) -> DeliveryIdentity,
    ) -> Self {
        let mut renamed = self.clone();
        if let Members::Channel { entry, .. } = &mut renamed.members {
            if let Some((_, canonical)) = entries.iter().find(|(concrete, _)| concrete == entry) {
                *entry = canonical.clone();
            }
        }
        if let Some(message) = &self.message {
            renamed.message = Some(relabel_message(message));
        }
        if let Some(delivery) = &self.delivery {
            renamed.delivery = Some(relabel_delivery(delivery));
        }
        renamed
    }

    /// `fork(node)` by `thread`.
    pub fn fork(thread: ThreadPath, node: impl Into<String>) -> Self {
        Self::control(StepKind::Fork, thread, node.into())
    }

    /// `join(node)` by `thread`.
    pub fn join(thread: ThreadPath, node: impl Into<String>) -> Self {
        Self::control(StepKind::Join, thread, node.into())
    }

    /// A step of `kind` by `thread` at `node` with no further member: a
    /// `fork`, `join` or `timeout`.
    pub(crate) fn control(kind: StepKind, thread: ThreadPath, node: String) -> Self {
        Self {
            kind,
            thread: Some(thread),
            node: Some(node),
            members: Members::Control,
            binder_record: None,
            removed: None,
            send_record: None,
            memory: None,
            actor: None,
            visibility_reads: Vec::new(),
            accesses: Vec::new(),
            race: None,
            children: Vec::new(),
            flow: None,
            message: None,
            delivery: None,
            business_effect: None,
            started: None,
        }
    }

    /// A side-effect-free operation recommendation at `node`.
    pub(crate) fn recommended(
        thread: ThreadPath,
        node: String,
        role: String,
        operation: String,
        receiver: Enc,
        arguments: Vec<Enc>,
    ) -> Self {
        Self {
            kind: StepKind::Recommend,
            thread: Some(thread),
            node: Some(node),
            members: Members::Recommendation {
                role,
                operation,
                receiver,
                arguments,
            },
            binder_record: None,
            removed: None,
            send_record: None,
            memory: None,
            actor: None,
            visibility_reads: Vec::new(),
            accesses: Vec::new(),
            race: None,
            children: Vec::new(),
            flow: None,
            message: None,
            delivery: None,
            business_effect: None,
            started: None,
        }
    }

    /// The `fence` at `node` by `thread`, with its `ordering` (ADR-027
    /// TS-2, SE-5).
    pub(crate) fn fence(thread: ThreadPath, node: String, ordering: AccessOrdering) -> Self {
        Self {
            kind: StepKind::Fence,
            thread: Some(thread),
            node: Some(node),
            members: Members::Fence { ordering },
            binder_record: None,
            removed: None,
            send_record: None,
            memory: None,
            actor: None,
            visibility_reads: Vec::new(),
            accesses: Vec::new(),
            race: None,
            children: Vec::new(),
            flow: None,
            message: None,
            delivery: None,
            business_effect: None,
            started: None,
        }
    }

    pub(crate) fn attempt(
        thread: ThreadPath,
        node: String,
        application: ModelTransition,
        receiver: Enc,
        arguments: Vec<Enc>,
        binder_record: Option<filament_exact::Value>,
    ) -> Self {
        Self {
            kind: StepKind::Attempt,
            thread: Some(thread),
            node: Some(node),
            members: Members::Attempt {
                operation: application.operation().to_owned(),
                application,
                receiver,
                arguments,
                choice: None,
            },
            binder_record,
            removed: None,
            send_record: None,
            memory: None,
            actor: None,
            visibility_reads: Vec::new(),
            accesses: Vec::new(),
            race: None,
            children: Vec::new(),
            flow: None,
            message: None,
            delivery: None,
            business_effect: None,
            started: None,
        }
    }

    /// This attempt, having chosen `choice` (FSpec FR-426 `memory_choice`).
    pub(crate) fn choosing(mut self, choice: Option<MemoryChoice>) -> Self {
        if let Members::Attempt { choice: held, .. } = &mut self.members {
            *held = choice;
        }
        self
    }

    pub(crate) fn observing_visibility(mut self, read: VisibilityRead) -> Self {
        self.visibility_reads.push(read);
        self
    }

    /// The shared RA loads this step observed, read-only (ADR-025 MF-2).
    pub fn visibility_reads(&self) -> &[VisibilityRead] {
        &self.visibility_reads
    }

    /// This attempt, having accessed a shared location of a weak `parallel`
    /// (ADR-025 DR-3). Like the memory component, it is no part of the
    /// identity.
    pub(crate) fn accessing(mut self, access: AccessRecord) -> Self {
        self.accesses.push(access);
        self
    }

    /// This attempt, having completed `race` (ADR-025 DR-4). It is no part
    /// of the identity.
    pub(crate) fn racing(mut self, race: Option<DataRace>) -> Self {
        self.race = race;
        self
    }

    /// This `fork`, having created the branch threads `children`. Like the
    /// memory component, they are no part of the identity.
    pub(crate) fn forking(mut self, children: Vec<ThreadPath>) -> Self {
        self.children = children;
        self
    }

    /// This `send`, `receive`, `duplicate` or `lose`, having moved the queued
    /// entries `flow` names. It is no part of the identity.
    pub(crate) fn flowing(mut self, flow: QueueFlow) -> Self {
        self.flow = Some(flow);
        self
    }

    pub(crate) fn identifying_message(mut self, message: MessageOccurrence) -> Self {
        self.message = Some(message);
        if matches!(&self.members, Members::Record { .. }) {
            self.members = Members::Control;
        }
        self
    }

    pub(crate) fn identifying_delivery(mut self, delivery: DeliveryIdentity) -> Self {
        self.delivery = Some(delivery);
        if matches!(&self.members, Members::Record { .. }) {
            self.members = Members::Control;
        }
        self
    }

    pub(crate) fn identifying_business_effect(mut self, effect: BusinessEffectOccurrence) -> Self {
        self.business_effect = Some(effect);
        if matches!(&self.members, Members::Record { .. }) {
            self.members = Members::Control;
        }
        self
    }

    /// The occurrence identity of a `send` transition.
    pub fn message(&self) -> Option<&MessageOccurrence> {
        self.message.as_ref()
    }

    /// The delivery copied or received by this transition.
    pub fn delivery(&self) -> Option<&DeliveryIdentity> {
        self.delivery.as_ref()
    }

    /// The occurrence identity of an `effect` transition.
    pub fn business_effect(&self) -> Option<&BusinessEffectOccurrence> {
        self.business_effect.as_ref()
    }

    /// The queued entries a `send`, `receive`, `duplicate` or `lose` moved;
    /// `None` for every other step.
    pub fn queue_flow(&self) -> Option<&QueueFlow> {
        self.flow.as_ref()
    }

    /// For a `fork`, the branch threads it creates; empty for every other
    /// step.
    pub fn fork_children(&self) -> &[ThreadPath] {
        &self.children
    }

    /// The shared-location access an attempt of a weak `parallel` makes; its
    /// thread, location, direction and `ordering`. `None` for every other
    /// step.
    pub fn access(&self) -> Option<&AccessRecord> {
        self.accesses.first()
    }

    /// The shared-location accesses an attempt takes in one multi-location
    /// apply step; empty for every other transition.
    pub fn accesses(&self) -> &[AccessRecord] {
        &self.accesses
    }

    /// The data race this step completes (ADR-025 DR-4); `None` for an
    /// explored step that completes none and for a step replayed from a
    /// counterexample under a memory model with no race summary.
    pub fn race(&self) -> Option<&DataRace> {
        self.race.as_ref()
    }

    /// A step of `kind` by `thread` at `node` that binds `record`: an
    /// `event`, `send`, `receive` or `finish`.
    pub(crate) fn record(
        kind: StepKind,
        thread: ThreadPath,
        node: String,
        record: Enc,
        value: filament_exact::Value,
    ) -> Self {
        Self {
            kind,
            thread: Some(thread),
            node: Some(node),
            members: Members::Record {
                record,
                recovery_summary: None,
            },
            binder_record: Some(value),
            removed: None,
            send_record: None,
            memory: None,
            actor: None,
            visibility_reads: Vec::new(),
            accesses: Vec::new(),
            race: None,
            children: Vec::new(),
            flow: None,
            message: None,
            delivery: None,
            business_effect: None,
            started: None,
        }
    }

    /// The root `finish` step and the instance recovery summary it closes.
    pub(crate) fn finish(
        thread: ThreadPath,
        node: String,
        record: Enc,
        value: filament_exact::Value,
        recovery_summary: &str,
    ) -> Self {
        let mut transition = Self::record(StepKind::Finish, thread, node, record, value);
        if let Members::Record {
            recovery_summary: summary,
            ..
        } = &mut transition.members
        {
            *summary = Some(recovery_summary.to_owned());
        }
        transition
    }

    /// A channel step of `kind`, `duplicate` or `lose`, on the queue of the
    /// channel `name` of protocol instance `instance`, and its queued
    /// `entry`.
    pub(crate) fn channel(kind: StepKind, name: String, instance: u64, entry: Enc) -> Self {
        Self {
            kind,
            thread: None,
            node: None,
            members: Members::Channel {
                name,
                instance,
                entry,
            },
            binder_record: None,
            removed: None,
            send_record: None,
            memory: None,
            actor: None,
            visibility_reads: Vec::new(),
            accesses: Vec::new(),
            race: None,
            children: Vec::new(),
            flow: None,
            message: None,
            delivery: None,
            business_effect: None,
            started: None,
        }
    }

    /// `cattempt` by the compensation thread `thread` of `registration`,
    /// applying `application` and binding the attempt record `record`
    /// (ADR-027 ST-11, TS-2).
    pub(crate) fn cattempt(
        thread: ThreadPath,
        registration: RegistrationKey,
        application: ModelTransition,
        receiver: Enc,
        arguments: Vec<Enc>,
        record: Enc,
    ) -> Self {
        Self {
            kind: StepKind::CAttempt,
            thread: Some(thread),
            node: None,
            members: Members::CAttempt {
                operation: application.operation().to_owned(),
                application,
                receiver,
                arguments,
                record,
                template: registration.template.clone(),
                registration,
            },
            binder_record: None,
            removed: None,
            send_record: None,
            memory: None,
            actor: None,
            visibility_reads: Vec::new(),
            accesses: Vec::new(),
            race: None,
            children: Vec::new(),
            flow: None,
            message: None,
            delivery: None,
            business_effect: None,
            started: None,
        }
    }

    /// `cend` by the compensation thread `thread` of `registration`, binding
    /// `record` when the recovery predicate reads its recovery binder
    /// (ADR-027 ST-12, FSpec FR-730).
    pub(crate) fn cend(
        thread: ThreadPath,
        registration: RegistrationKey,
        record: Option<(Enc, filament_exact::Value)>,
    ) -> Self {
        let (record_enc, binder_record) = record
            .map(|(encoded, value)| (Some(encoded), Some(value)))
            .unwrap_or((None, None));
        Self {
            kind: StepKind::CEnd,
            thread: Some(thread),
            node: None,
            members: Members::CEnd {
                template: registration.template.clone(),
                registration,
                record: record_enc,
            },
            binder_record,
            removed: None,
            send_record: None,
            memory: None,
            actor: None,
            visibility_reads: Vec::new(),
            accesses: Vec::new(),
            race: None,
            children: Vec::new(),
            flow: None,
            message: None,
            delivery: None,
            business_effect: None,
            started: None,
        }
    }

    /// `cexpire` removes the compensation thread and times out its
    /// registration without evaluating recovery (ADR-027 ST-18).
    pub(crate) fn c_expire(thread: ThreadPath, registration: RegistrationKey) -> Self {
        Self {
            kind: StepKind::CExpire,
            thread: Some(thread),
            node: None,
            members: Members::CEnd {
                template: registration.template.clone(),
                registration,
                record: None,
            },
            binder_record: None,
            removed: None,
            send_record: None,
            memory: None,
            actor: None,
            visibility_reads: Vec::new(),
            accesses: Vec::new(),
            race: None,
            children: Vec::new(),
            flow: None,
            message: None,
            delivery: None,
            business_effect: None,
            started: None,
        }
    }

    /// A failed or timed-out compensation attempt, binding `record` but
    /// leaving the model state unchanged (ADR-027 ST-16, ST-17).
    pub(crate) fn c_outcome(
        kind: StepKind,
        thread: ThreadPath,
        registration: RegistrationKey,
        application: ModelTransition,
        receiver: Enc,
        arguments: Vec<Enc>,
        record: (Enc, filament_exact::Value),
    ) -> Self {
        debug_assert!(matches!(kind, StepKind::CFail | StepKind::CTimeout));
        Self {
            kind,
            thread: Some(thread),
            node: None,
            members: Members::COutcome {
                operation: application.operation().to_owned(),
                application,
                receiver,
                arguments,
                record: record.0,
                template: registration.template.clone(),
                registration,
            },
            binder_record: Some(record.1),
            removed: None,
            send_record: None,
            memory: None,
            actor: None,
            visibility_reads: Vec::new(),
            accesses: Vec::new(),
            race: None,
            children: Vec::new(),
            flow: None,
            message: None,
            delivery: None,
            business_effect: None,
            started: None,
        }
    }

    pub(crate) fn memory(identity: MemoryStepId) -> Self {
        Self {
            kind: StepKind::Memory,
            thread: None,
            node: None,
            members: Members::Memory { identity },
            binder_record: None,
            removed: None,
            send_record: None,
            memory: None,
            actor: None,
            visibility_reads: Vec::new(),
            accesses: Vec::new(),
            race: None,
            children: Vec::new(),
            flow: None,
            message: None,
            delivery: None,
            business_effect: None,
            started: None,
        }
    }

    /// The `activate` step that starts instance `ordinal`.
    pub(crate) fn activate_instance(record: Enc, ordinal: u64) -> Self {
        let mut step = Self::activate(record);
        step.started = Some(ordinal);
        step
    }

    /// The ordinal of the instance an `activate` step starts.
    pub fn started_instance(&self) -> Option<u64> {
        self.started
    }

    /// `activate` by the environment of an `on each` clause with the trigger
    /// `record` (ADR-027 ST-13).
    pub(crate) fn activate(record: Enc) -> Self {
        Self {
            kind: StepKind::Activate,
            thread: None,
            node: None,
            members: Members::Record {
                record,
                recovery_summary: None,
            },
            binder_record: None,
            removed: None,
            send_record: None,
            memory: None,
            actor: None,
            visibility_reads: Vec::new(),
            accesses: Vec::new(),
            race: None,
            children: Vec::new(),
            flow: None,
            message: None,
            delivery: None,
            business_effect: None,
            started: None,
        }
    }

    /// `spawn` or `retire` (`kind`) of `object` as an instance of `role` in
    /// protocol instance `instance` (ADR-027 ST-14, ST-15).
    pub(crate) fn role(
        kind: StepKind,
        instance: u64,
        role: String,
        object: ObjectReference,
    ) -> Self {
        Self {
            kind,
            thread: None,
            node: None,
            members: Members::Role {
                role,
                object,
                instance,
            },
            binder_record: None,
            removed: None,
            send_record: None,
            memory: None,
            actor: None,
            visibility_reads: Vec::new(),
            accesses: Vec::new(),
            race: None,
            children: Vec::new(),
            flow: None,
            message: None,
            delivery: None,
            business_effect: None,
            started: None,
        }
    }

    /// This step, taken `by` the instance `actor` of a replicated role
    /// (ADR-027 RR-2).
    pub(crate) fn acting(mut self, actor: Actor) -> Self {
        self.actor = Some(actor);
        self
    }

    /// The instance of a replicated role this step is taken by.
    pub fn actor(&self) -> Option<&Actor> {
        self.actor.as_ref()
    }

    /// For a `spawn` or `retire`, the replicated role, the object and the
    /// protocol instance's ordinal.
    pub fn role_instance(&self) -> Option<(&str, &ObjectReference, u64)> {
        match &self.members {
            Members::Role {
                role,
                object,
                instance,
            } => Some((role, object, *instance)),
            _ => None,
        }
    }

    /// This step, recording that it took `removed` off its queue.
    pub(crate) fn removing(mut self, removed: QueueEvent) -> Self {
        self.removed = Some(removed);
        self
    }

    /// This `send` step, carrying its send record (PX-1).
    pub(crate) fn recording(mut self, record: SendRecord) -> Self {
        self.send_record = Some(record);
        self
    }

    /// This step carrying `record` as its send record, or none, as a
    /// counterexample from outside may: replay refuses a `send` without one
    /// and any other step with one (PX-2).
    #[cfg(any(test, feature = "test-support"))]
    pub fn carrying(mut self, record: Option<SendRecord>) -> Self {
        self.send_record = record;
        self
    }

    /// Replace only a recorded recommendation's argument vector with that
    /// of another genuine recommendation, for replay tampering tests.
    #[cfg(any(test, feature = "test-support"))]
    pub fn with_recommendation_arguments_from(mut self, other: &Self) -> Self {
        if let (
            Members::Recommendation { arguments, .. },
            Members::Recommendation {
                arguments: replacement,
                ..
            },
        ) = (&mut self.members, &other.members)
        {
            *arguments = replacement.clone();
        }
        self
    }

    /// A `send` step's send record (ADR-027 ST-3, PX-1); `None` for every
    /// other step.
    pub fn send_record(&self) -> Option<&SendRecord> {
        self.send_record.as_ref()
    }

    /// This step, carrying `component`, its post-state's memory component
    /// (ADR-025 MK-1).
    pub(crate) fn with_memory(mut self, component: CarriedComponent) -> Self {
        self.memory = Some(component);
        self
    }

    /// This step carrying `component` as its post-state's memory
    /// component, or none, as a counterexample from outside may: replay
    /// refuses one that differs from the recomputed component (FR-227).
    #[cfg(any(test, feature = "test-support"))]
    pub fn carrying_memory(mut self, component: Option<CarriedComponent>) -> Self {
        self.memory = component;
        self
    }

    /// The post-state's memory component a counterexample or replay step
    /// over a subject with a weak `parallel` carries (ADR-025 MK-1, set by
    /// `SubjectSystem::reported`); `None` for an explored successor and over
    /// a subject whose every `parallel` resolves to `sc`.
    pub fn memory_component(&self) -> Option<&CarriedComponent> {
        self.memory.as_ref()
    }

    /// This attempt, naming `choice` as its message or slot, as a
    /// counterexample from outside may: replay refuses a depth the state
    /// has no message or slot at (FR-227).
    #[cfg(any(test, feature = "test-support"))]
    pub fn naming(self, choice: Option<MemoryChoice>) -> Self {
        self.choosing(choice)
    }

    /// The message or slot an access chose (FSpec FR-426 `memory_choice`);
    /// `None` for a step whose memory model chooses none.
    pub fn memory_choice(&self) -> Option<&MemoryChoice> {
        match &self.members {
            Members::Attempt { choice, .. } => choice.as_ref(),
            _ => None,
        }
    }

    /// The anchor the step's position is observed with (ADR-027 PB-2,
    /// ADR-025 MS-2): an attempt's operation anchor, a memory step's
    /// `memory` anchor naming it, and every other step's `protocol` anchor.
    pub fn anchor(&self) -> PositionAnchor<'_> {
        match &self.members {
            Members::Attempt { operation, .. }
            | Members::Recommendation { operation, .. }
            | Members::CAttempt { operation, .. }
            | Members::COutcome { operation, .. } => PositionAnchor::Operation(operation),
            Members::Memory { identity } => PositionAnchor::Memory(identity),
            Members::Channel { name, .. } => PositionAnchor::Protocol {
                step: self.kind,
                node: None,
                channel: Some(name),
            },
            Members::Control
            | Members::Record { .. }
            | Members::Fence { .. }
            | Members::Role { .. }
            | Members::CEnd { .. } => PositionAnchor::Protocol {
                step: self.kind,
                node: self.node.as_deref(),
                channel: None,
            },
        }
    }

    /// The entry this step took off a channel's queue, if any.
    pub(crate) fn removed(&self) -> Option<&QueueEvent> {
        self.removed.as_ref()
    }

    /// The step's kind.
    pub fn kind(&self) -> StepKind {
        self.kind
    }

    /// The typed recommendation carried by a `recommend` step.
    pub fn recommendation(&self) -> Option<ProtocolRecommendation> {
        let Members::Recommendation {
            role,
            operation,
            receiver,
            arguments,
        } = &self.members
        else {
            return None;
        };
        let canonical = |value: &Enc| {
            filament_canonical::to_vec(value, filament_canonical::Limits::new(u64::MAX))
                .ok()
                .and_then(|bytes| String::from_utf8(bytes).ok())
        };
        Some(ProtocolRecommendation {
            node: self.node.clone()?,
            role: role.clone(),
            instance: self.thread.as_ref()?.instance,
            actor: match &self.actor {
                Some(actor) => Some(canonical(&reference_enc(&actor.object))?),
                None => None,
            },
            operation: operation.clone(),
            receiver: canonical(receiver)?,
            arguments: arguments
                .iter()
                .map(canonical)
                .collect::<Option<Vec<_>>>()?,
        })
    }

    /// The complete FR-822 recommendation in canonical JSON, when this is
    /// a recommendation step. Uses the same projection as the trace writer.
    ///
    /// # Errors
    /// Returns the canonical writer's refusal for an unencodable transition.
    pub fn recommendation_document(&self) -> Result<Option<Vec<u8>>, Error> {
        self.recommendation_enc()
            .map(|record| {
                filament_canonical::to_vec(&record, filament_canonical::Limits::new(u64::MAX))
            })
            .transpose()
    }

    fn recommendation_enc(&self) -> Option<Enc> {
        matches!(&self.members, Members::Recommendation { .. })
            .then(|| projected_enc(&RecommendationIdentity(self)))
    }

    /// The per-attempt compensation outcome named by this transition.
    /// Aggregate recovery labels are carried by registration state and are
    /// intentionally not inferred from a successful attempt.
    pub fn compensation_outcome(&self) -> Option<&'static str> {
        match self.kind {
            StepKind::CAttempt => Some("successful"),
            StepKind::CFail => Some("failed"),
            StepKind::CTimeout => Some("timed-out"),
            _ => None,
        }
    }

    /// For a `fence`, its `ordering`.
    pub fn fence_ordering(&self) -> Option<AccessOrdering> {
        match &self.members {
            Members::Fence { ordering } => Some(*ordering),
            _ => None,
        }
    }

    /// For a `receive`, the channel's qualified name, the protocol
    /// instance's ordinal and the static declaration path of the send node
    /// whose entry it took off the queue.
    pub fn received(&self) -> Option<(&str, u64, &str)> {
        match &self.removed {
            Some(QueueEvent {
                channel,
                instance,
                send,
                removal: Removal::Received,
            }) => Some((channel, *instance, send)),
            _ => None,
        }
    }

    /// Whether the step counts for interval distance (ADR-027 PB-3).
    pub const fn counts(&self) -> bool {
        self.kind.counts()
    }

    /// For a compensation step, its template's qualified name.
    pub fn template(&self) -> Option<&str> {
        self.registration().map(|key| key.template.as_str())
    }

    /// For a compensation step, the registration its thread acts on.
    pub fn registration(&self) -> Option<&RegistrationKey> {
        match &self.members {
            Members::CAttempt { registration, .. }
            | Members::COutcome { registration, .. }
            | Members::CEnd { registration, .. } => Some(registration),
            Members::Attempt { .. }
            | Members::Recommendation { .. }
            | Members::Control
            | Members::Record { .. }
            | Members::Channel { .. }
            | Members::Memory { .. }
            | Members::Role { .. }
            | Members::Fence { .. } => None,
        }
    }

    /// The actual retained record encoding. An unread recovery record stays
    /// absent; this does not reconstruct a semantic Value or establish origin.
    #[implements("FSpec-FR-737-AC-7")]
    pub fn record_encoding(&self) -> Option<&(impl Encode + ProtocolWireEncode)> {
        match &self.members {
            Members::Record { record, .. }
            | Members::CAttempt { record, .. }
            | Members::COutcome { record, .. } => Some(record),
            Members::Channel { entry, .. } => Some(entry),
            Members::CEnd { record, .. } => record.as_ref(),
            _ => None,
        }
    }

    /// The recovery summary retained by the actual native Finish step.
    /// The successor may already have removed that instance. No other step
    /// acquires a summary, and no record Boolean is classified here.
    #[implements("FSpec-FR-736-AC-3")]
    pub fn finished_recovery_summary(&self) -> Option<&str> {
        if self.kind != StepKind::Finish {
            return None;
        }
        match &self.members {
            Members::Record {
                recovery_summary, ..
            } => recovery_summary.as_deref(),
            _ => None,
        }
    }

    /// The owning thread's path; `None` for a channel or memory step.
    pub fn thread(&self) -> Option<&ThreadPath> {
        self.thread.as_ref()
    }

    /// The node's static declaration path; `None` for a channel, memory,
    /// compensation step.
    pub fn node(&self) -> Option<&str> {
        self.node.as_deref()
    }

    /// For an `attempt`, `cattempt`, `cfail` or `ctimeout`, the FR-120
    /// transition identity of the application it names (ADR-027 TS-3).
    pub fn application(&self) -> Option<&ModelTransition> {
        match &self.members {
            Members::Attempt { application, .. }
            | Members::CAttempt { application, .. }
            | Members::COutcome { application, .. } => Some(application),
            Members::Control
            | Members::Recommendation { .. }
            | Members::Record { .. }
            | Members::Channel { .. }
            | Members::Memory { .. }
            | Members::Fence { .. }
            | Members::Role { .. }
            | Members::CEnd { .. } => None,
        }
    }

    /// The application the step applies: [`Self::application`] of an
    /// `attempt` or a `cattempt`, the only steps FSpec FR-430 puts in the
    /// operation's fairness classes. A `cfail` or `ctimeout` names an
    /// application and applies nothing (FSpec FR-736).
    pub fn applied_application(&self) -> Option<&ModelTransition> {
        match &self.members {
            Members::Attempt { application, .. } | Members::CAttempt { application, .. } => {
                Some(application)
            }
            Members::COutcome { .. }
            | Members::Control
            | Members::Recommendation { .. }
            | Members::Record { .. }
            | Members::Channel { .. }
            | Members::Memory { .. }
            | Members::Fence { .. }
            | Members::Role { .. }
            | Members::CEnd { .. } => None,
        }
    }

    /// The typed value carried by a bound `attempt` result, `event`, `send`,
    /// `receive`, compensation attempt, `finish` or recovery-view `cend`
    /// transition. It is diagnostic metadata outside the transition identity.
    pub fn binder_record(&self) -> Option<&filament_exact::Value> {
        self.binder_record.as_ref()
    }

    /// For a memory step, its identity (ADR-027 SE-1 d).
    pub fn memory_step(&self) -> Option<&MemoryStepId> {
        match &self.members {
            Members::Memory { identity } => Some(identity),
            Members::Attempt { .. }
            | Members::Recommendation { .. }
            | Members::Control
            | Members::Record { .. }
            | Members::Channel { .. }
            | Members::Fence { .. }
            | Members::Role { .. }
            | Members::CAttempt { .. }
            | Members::COutcome { .. }
            | Members::CEnd { .. } => None,
        }
    }

    /// For a `duplicate` or `lose`, the channel's qualified name and its
    /// protocol instance's ordinal.
    pub fn channel_queue(&self) -> Option<(&str, u64)> {
        match &self.members {
            Members::Channel { name, instance, .. } => Some((name, *instance)),
            Members::Attempt { .. }
            | Members::Recommendation { .. }
            | Members::Control
            | Members::Record { .. }
            | Members::Memory { .. }
            | Members::Fence { .. }
            | Members::Role { .. }
            | Members::CAttempt { .. }
            | Members::COutcome { .. }
            | Members::CEnd { .. } => None,
        }
    }
}

impl PartialEq for ProtocolTransition {
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind
            && self.thread == other.thread
            && self.node == other.node
            && self.members == other.members
            && self.actor == other.actor
            && self.message == other.message
            && self.delivery == other.delivery
            && self.business_effect == other.business_effect
    }
}

impl Eq for ProtocolTransition {}

/// A total order consistent with equality: by kind, thread, node and the
/// identity's members, so a step's send record and queue removal, which are
/// not part of its identity, do not order it. It is not the canonical order
/// of FR-101, which is the order of the identities' JCS bytes.
impl Ord for ProtocolTransition {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (
            self.kind,
            &self.thread,
            &self.node,
            &self.members,
            &self.message,
            &self.delivery,
            &self.business_effect,
        )
            .cmp(&(
                other.kind,
                &other.thread,
                &other.node,
                &other.members,
                &other.message,
                &other.delivery,
                &other.business_effect,
            ))
    }
}

impl PartialOrd for ProtocolTransition {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Encode for ProtocolTransition {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        write_projected(self, writer)
    }
}

/// Why a waiting thread waits (ADR-027 PD-4, FSpec FR-429).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WaitCause {
    /// An attempt whose first false selected precondition, in clause order,
    /// is the one named.
    Precondition {
        /// The clause's name.
        clause: String,
    },
    /// An attempt whose preconditions hold and no post-state satisfies its
    /// postconditions within the frame.
    NoPostState,
    /// An event, attempt or `finish` whose constraint no record satisfies,
    /// or a `send` whose constraint no payload satisfies.
    Constraint,
    /// A `receive` with no entry of its send queued, and none lost since
    /// the last was received.
    EmptyQueue {
        /// The channel's qualified name.
        channel: String,
    },
    /// A `receive` whose send's entries all wait behind the head of a `fifo`
    /// queue that another send of the channel put there.
    HeadBlocked {
        /// The channel's qualified name.
        channel: String,
    },
    /// A `send` under `overflow block` whose queue is at capacity for every
    /// payload its constraint admits.
    FullQueue {
        /// The channel's qualified name.
        channel: String,
    },
    /// A `receive` with no entry of its send queued, whose last removal on
    /// the reported prefix was a loss, not a `receive`.
    Displaced {
        /// The channel's qualified name.
        channel: String,
    },
    /// A false `check`.
    CheckFalse {
        /// The `check` node's static declaration path.
        node: String,
    },
    /// A join, naming the branch threads it still waits for.
    JoinWaiting {
        /// The threads, in ascending JCS bytes of their paths.
        threads: Vec<ThreadPath>,
    },
    /// The root at `finish` while other threads of its instance are
    /// `running`, naming them.
    FinishWaiting {
        /// The threads, in ascending JCS bytes of their paths.
        threads: Vec<ThreadPath>,
    },
    /// A compensation thread at its first compensation attempt after a
    /// step of its template's commit node has occurred in its instance,
    /// naming the template.
    CommitClosed {
        /// The template's qualified name.
        template: String,
    },
    /// An event, attempt, send, receive or compensation attempt owned by a
    /// replicated role that has no live instance and no enabled `spawn`,
    /// naming the role.
    NoRoleInstance {
        /// The replicated role's name.
        role: String,
    },
    /// A step disabled only by its memory model's gate.
    Gate,
}

/// One waiting thread of a deadlocked state (ADR-027 PD-4).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BlockedThread {
    /// The thread's path.
    pub path: ThreadPath,
    /// Its rest point.
    pub rest_point: RestPoint,
    /// Why it waits.
    pub cause: WaitCause,
}

#[cfg(test)]
mod occurrence_identity_tests {
    use super::{BusinessEffectOccurrence, CarriedComponent, MessageOccurrence, ThreadPath};
    use crate::simulation::model::encode::Enc;
    use fsl_foundation::diagnostic::EncodingRefusal;
    use filament_semantic_value::identity_limits::IdentityLimits;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-259-AC-6", "FR-259-AC-7")]
    fn carried_memory_component_uses_the_exact_identity_allowance() {
        let component = Enc::text("payload");
        let expected = "\"payload\"";
        let size = u64::try_from(expected.len()).expect("small literal size");
        for bound in [size, u64::MAX, IdentityLimits::default().input_bytes] {
            let written = CarriedComponent::of_with_identity(
                &component,
                IdentityLimits::default().with_input_bytes(bound),
            )
            .expect("the complete component fits");
            assert_eq!(written.as_str(), expected);
        }
        for bound in [0, size - 1] {
            let result = CarriedComponent::of_with_identity(
                &component,
                IdentityLimits::default().with_input_bytes(bound),
            );
            let Err(EncodingRefusal::Limit(limit)) = result else {
                panic!("a component byte denial retains its typed limit");
            };
            assert_eq!(limit.setting(), fsl_foundation::Setting::IdentityInputBytes);
            assert_eq!(limit.configured_bound(), bound);
            assert!(limit.actual() > u128::from(bound));
            if bound == size - 1 {
                assert_eq!(limit.actual(), u128::from(size));
            }
        }
    }

    #[test]
    #[trace("FR-1048-AC-2", "FR-894-AC-1")]
    fn distinct_static_nodes_keep_distinct_occurrences() {
        let path = ThreadPath::root(3);
        let first_message = MessageOccurrence::new(3, "Main/First".to_owned(), path.clone(), 0);
        let second_message = MessageOccurrence::new(3, "Main/Second".to_owned(), path.clone(), 0);
        assert_ne!(first_message, second_message);
        assert_ne!(first_message.enc(), second_message.enc());

        let first_effect =
            BusinessEffectOccurrence::new(3, "Main/First".to_owned(), path.clone(), 0);
        let second_effect = BusinessEffectOccurrence::new(3, "Main/Second".to_owned(), path, 0);
        assert_ne!(first_effect, second_effect);
        assert_ne!(first_effect.enc(), second_effect.enc());
    }
}

#[cfg(test)]
mod send_record_encoding_tests {
    use super::{Enc, SendOutcome, SendRecord};
    use serde_json::Value;

    fn json(record: &SendRecord) -> Value {
        let bytes = filament_canonical::to_vec(record, filament_canonical::Limits::new(1 << 20))
            .expect("send record encodes");
        serde_json::from_slice(&bytes).expect("send record is JSON")
    }

    #[test]
    fn interval_entries_encode_outcomes_and_displacements_without_legacy_scalars() {
        let no_displacement = SendRecord::interval(
            "Flow::Pay".to_owned(),
            Enc::Bool(true),
            2,
            vec![SendOutcome::Accepted, SendOutcome::Rejected],
            vec![None, None],
            0,
            None,
        );
        let no_displacement = json(&no_displacement);
        assert_eq!(no_displacement["entries"][0]["outcome"], "accepted");
        assert_eq!(no_displacement["entries"][0]["displaced"], Value::Null);
        assert_eq!(no_displacement["entries"][1]["outcome"], "rejected");
        assert_eq!(no_displacement["entries"][1]["displaced"], Value::Null);
        assert!(no_displacement.get("outcome").is_none());
        assert!(no_displacement.get("displaced").is_none());

        let with_displacement = SendRecord::interval(
            "Flow::Pay".to_owned(),
            Enc::Bool(true),
            2,
            vec![SendOutcome::Accepted, SendOutcome::Accepted],
            vec![None, Some(Enc::text("removed-queue-entry"))],
            0,
            Some(Enc::text("removed-queue-entry")),
        );
        let with_displacement = json(&with_displacement);
        assert_eq!(with_displacement["entries"][0]["displaced"], Value::Null);
        assert_eq!(
            with_displacement["entries"][1]["displaced"],
            "removed-queue-entry"
        );
        assert!(with_displacement.get("outcome").is_none());
        assert!(with_displacement.get("displaced").is_none());

        let ordinary = SendRecord::new(
            "Flow::Pay".to_owned(),
            Enc::Bool(true),
            SendOutcome::Accepted,
            Some(Enc::text("removed-queue-entry")),
        );
        let ordinary = json(&ordinary);
        assert_eq!(ordinary["outcome"], "accepted");
        assert_eq!(ordinary["displaced"], "removed-queue-entry");
        assert!(ordinary.get("entries").is_none());
    }
}

impl IdentityProjection for PathStep {
    const TAG: Option<&'static str> = None;
    fn fields<'a, E>(
        &'a self,
        mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
            Self::Branch {
                node,
                branch,
                ordinal,
            } => {
                emit("node", IdentityValue::Text(node))?;
                emit("branch", IdentityValue::Text(branch))?;
                emit("ordinal", IdentityValue::Ordinal(*ordinal))
            }
            Self::Compensation { template, ordinal } => {
                emit("template", IdentityValue::Text(template))?;
                emit("ordinal", IdentityValue::Ordinal(*ordinal))
            }
        }
    }
}

impl IdentityProjection for ThreadPath {
    const TAG: Option<&'static str> = Some("thread-path");
    fn fields<'a, E>(
        &'a self,
        mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        emit("instance", IdentityValue::Ordinal(self.instance))?;
        emit("steps", IdentityValue::Steps(&self.steps))
    }
}

impl IdentityProjection for MessageOccurrence {
    const TAG: Option<&'static str> = Some("message-occurrence");
    fn fields<'a, E>(
        &'a self,
        mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        emit("instance", IdentityValue::Ordinal(self.instance))?;
        emit("node", IdentityValue::Text(&self.node))?;
        emit("path", IdentityValue::Thread(&self.path))?;
        emit("ordinal", IdentityValue::Ordinal(self.ordinal))
    }
}

impl IdentityProjection for DeliveryIdentity {
    const TAG: Option<&'static str> = Some("delivery-identity");
    fn fields<'a, E>(
        &'a self,
        mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        emit("message", IdentityValue::Message(&self.message))?;
        emit("index", IdentityValue::Ordinal(self.index))
    }
}

impl IdentityProjection for BusinessEffectOccurrence {
    const TAG: Option<&'static str> = Some("business-effect-occurrence");
    fn fields<'a, E>(
        &'a self,
        mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        emit("instance", IdentityValue::Ordinal(self.instance))?;
        emit("node", IdentityValue::Text(&self.node))?;
        emit("path", IdentityValue::Thread(&self.path))?;
        emit("ordinal", IdentityValue::Ordinal(self.ordinal))
    }
}

struct RegistrationIdentity<'a> {
    template: &'a str,
    thread: &'a ThreadPath,
    ordinal: u64,
}

fn registration_fields<'a, E>(
    template: &'a str,
    thread: &'a ThreadPath,
    ordinal: u64,
    mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
) -> Result<(), E> {
    emit("template", IdentityValue::Text(template))?;
    emit("thread", IdentityValue::Thread(thread))?;
    emit("ordinal", IdentityValue::Ordinal(ordinal))
}

impl IdentityProjection for RegistrationIdentity<'_> {
    const TAG: Option<&'static str> = Some("registration");
    fn fields<'a, E>(
        &'a self,
        emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        registration_fields(self.template, self.thread, self.ordinal, emit)
    }
}

impl IdentityProjection for RegistrationKey {
    const TAG: Option<&'static str> = Some("registration");
    fn fields<'a, E>(
        &'a self,
        emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        registration_fields(&self.template, &self.thread, self.ordinal, emit)
    }
}

struct RestIdentity<'a> {
    kind: RestKind,
    node: Option<&'a str>,
}

impl IdentityProjection for RestIdentity<'_> {
    const TAG: Option<&'static str> = Some("rest");
    fn fields<'a, E>(
        &'a self,
        mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        emit("kind", IdentityValue::Text(self.kind.text()))?;
        emit(
            "node",
            self.node.map_or(IdentityValue::Null, IdentityValue::Text),
        )
    }
}

impl IdentityProjection for SendRecord {
    const TAG: Option<&'static str> = Some("send-record");
    fn fields<'a, E>(
        &'a self,
        mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        emit("channel", IdentityValue::Text(&self.channel))?;
        emit("payload", IdentityValue::Tree(&self.payload))?;
        if let Some(interval) = &self.interval {
            emit("count", IdentityValue::Ordinal(interval.count))?;
            emit(
                "entries",
                IdentityValue::Entries(&interval.outcomes, &interval.displacements),
            )?;
            emit("pending", IdentityValue::Ordinal(interval.pending))?;
        } else {
            emit("outcome", IdentityValue::Text(self.outcome.text()))?;
            emit("displaced", encoded(self.displaced.as_ref()))?;
        }
        Ok(())
    }
}

impl IdentityProjection for ProtocolTransition {
    const TAG: Option<&'static str> = Some("protocol-transition");
    fn fields<'a, E>(
        &'a self,
        mut emit: impl FnMut(&'static str, IdentityValue<'a>) -> Result<(), E>,
    ) -> Result<(), E> {
        emit("step", IdentityValue::Text(self.kind.text()))?;
        if let Some(thread) = &self.thread {
            emit("thread", IdentityValue::Thread(thread))?;
        }
        if let Some(node) = &self.node {
            emit("node", IdentityValue::Text(node))?;
        }
        if let Some(actor) = &self.actor {
            emit("actor", IdentityValue::Reference(&actor.object))?;
        }
        if let Some(message) = &self.message {
            emit("message", IdentityValue::Message(message))?;
        }
        if let Some(delivery) = &self.delivery {
            emit("delivery", IdentityValue::Delivery(delivery))?;
        }
        if let Some(effect) = &self.business_effect {
            emit("business_effect", IdentityValue::Effect(effect))?;
        }
        match &self.members {
            Members::Attempt {
                operation,
                receiver,
                arguments,
                choice,
                ..
            } => {
                emit("operation", IdentityValue::Text(operation))?;
                emit("receiver", IdentityValue::Tree(receiver))?;
                emit("arguments", IdentityValue::Trees(arguments))?;
                if let Some(choice) = choice {
                    emit("memory_choice", IdentityValue::Choice(choice))?;
                }
            }
            Members::Recommendation { .. } => {
                emit("recommendation", IdentityValue::Recommendation(self))?
            }
            Members::Control => {}
            Members::Record {
                record,
                recovery_summary,
            } if self.message.is_none()
                && self.delivery.is_none()
                && self.business_effect.is_none() =>
            {
                emit("record", IdentityValue::Tree(record))?;
                if let Some(summary) = recovery_summary {
                    emit("recovery_summary", IdentityValue::Text(summary))?;
                }
            }
            Members::Record { .. } => {}
            Members::Channel {
                name,
                instance,
                entry,
            } => {
                emit("channel", IdentityValue::Channel(name, *instance))?;
                emit("entry", IdentityValue::Tree(entry))?;
            }
            Members::Memory { identity } => emit("memory_step", IdentityValue::Memory(identity))?,
            Members::Fence { ordering } => emit("ordering", IdentityValue::Text(ordering.label()))?,
            Members::CAttempt {
                operation,
                receiver,
                arguments,
                record,
                template,
                registration,
                ..
            }
            | Members::COutcome {
                operation,
                receiver,
                arguments,
                record,
                template,
                registration,
                ..
            } => {
                emit("operation", IdentityValue::Text(operation))?;
                emit("receiver", IdentityValue::Tree(receiver))?;
                emit("arguments", IdentityValue::Trees(arguments))?;
                emit("record", IdentityValue::Tree(record))?;
                emit("template", IdentityValue::Text(template))?;
                emit("registration", IdentityValue::Registration(registration))?;
            }
            Members::CEnd {
                template,
                registration,
                record,
            } => {
                emit("template", IdentityValue::Text(template))?;
                emit("registration", IdentityValue::Registration(registration))?;
                if let Some(record) = record {
                    emit("record", IdentityValue::Tree(record))?;
                }
            }
            Members::Role {
                role,
                object,
                instance,
            } => {
                emit("role", IdentityValue::Text(role))?;
                emit("object", IdentityValue::Reference(object))?;
                emit("instance", IdentityValue::Ordinal(*instance))?;
            }
        }
        Ok(())
    }
}

impl ThreadPath {
    #[implements("FR-895-AC-54")]
    pub(super) fn admit_prefix_ownership(
        &self,
        scope: &crate::simulation::model::OwnershipScope<'_>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        scope.visit()?;
        scope.vector(&self.steps, |step| {
            scope.visit()?;
            match step {
                PathStep::Branch { node, branch, .. } => {
                    scope.text(|| node)?;
                    scope.text(|| branch)
                }
                PathStep::Compensation { template, .. } => scope.text(|| template),
            }
        })
    }
}
impl MessageOccurrence {
    #[implements("FR-895-AC-54")]
    pub(super) fn admit_prefix_ownership(
        &self,
        scope: &crate::simulation::model::OwnershipScope<'_>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        scope.visit()?;
        scope.text(|| &self.node)?;
        self.path.admit_prefix_ownership(scope)
    }
}
impl RegistrationKey {
    #[implements("FR-895-AC-54")]
    fn admit_prefix_ownership(
        &self,
        scope: &crate::simulation::model::OwnershipScope<'_>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        scope.visit()?;
        scope.text(|| &self.template)?;
        self.thread.admit_prefix_ownership(scope)
    }
}
impl SendRecord {
    #[implements("FR-895-AC-54")]
    fn admit_prefix_ownership(
        &self,
        scope: &crate::simulation::model::OwnershipScope<'_>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        scope.visit()?;
        scope.text(|| &self.channel)?;
        self.payload.admit_prefix_ownership(scope)?;
        if let Some(displaced) = &self.displaced {
            displaced.admit_prefix_ownership(scope)?;
        }
        if let Some(interval) = &self.interval {
            scope.visit()?;
            scope.vector(&interval.outcomes, |_| Ok(()))?;
            scope.vector(&interval.displacements, |value| {
                if let Some(value) = value {
                    value.admit_prefix_ownership(scope)?;
                }
                Ok(())
            })?;
        }
        Ok(())
    }
}
impl Members {
    #[implements("FR-895-AC-54")]
    fn admit_prefix_ownership(
        &self,
        scope: &crate::simulation::model::OwnershipScope<'_>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        use crate::simulation::model::{own_reference, own_transition};
        scope.visit()?;
        match self {
            Self::Attempt {
                application,
                operation,
                receiver,
                arguments,
                choice: _,
            } => {
                own_transition(application, scope)?;
                scope.text(|| operation)?;
                receiver.admit_prefix_ownership(scope)?;
                scope.vector(arguments, |value| value.admit_prefix_ownership(scope))
            }
            Self::Recommendation {
                role,
                operation,
                receiver,
                arguments,
            } => {
                scope.text(|| role)?;
                scope.text(|| operation)?;
                receiver.admit_prefix_ownership(scope)?;
                scope.vector(arguments, |value| value.admit_prefix_ownership(scope))
            }
            Self::Control | Self::Fence { .. } => Ok(()),
            Self::Record {
                record,
                recovery_summary,
            } => {
                record.admit_prefix_ownership(scope)?;
                scope.optional_text(|| recovery_summary.as_deref())
            }
            Self::Channel { name, entry, .. } => {
                scope.text(|| name)?;
                entry.admit_prefix_ownership(scope)
            }
            Self::Memory { identity } => {
                scope.visit()?;
                identity.thread.admit_prefix_ownership(scope)
            }
            Self::CAttempt {
                application,
                operation,
                receiver,
                arguments,
                record,
                template,
                registration,
            }
            | Self::COutcome {
                application,
                operation,
                receiver,
                arguments,
                record,
                template,
                registration,
            } => {
                own_transition(application, scope)?;
                scope.text(|| operation)?;
                receiver.admit_prefix_ownership(scope)?;
                scope.vector(arguments, |value| value.admit_prefix_ownership(scope))?;
                record.admit_prefix_ownership(scope)?;
                scope.text(|| template)?;
                registration.admit_prefix_ownership(scope)
            }
            Self::CEnd {
                template,
                registration,
                record,
            } => {
                scope.text(|| template)?;
                registration.admit_prefix_ownership(scope)?;
                if let Some(record) = record {
                    record.admit_prefix_ownership(scope)?;
                }
                Ok(())
            }
            Self::Role { role, object, .. } => {
                scope.text(|| role)?;
                own_reference(object, scope)
            }
        }
    }
}
impl ProtocolTransition {
    #[implements("FR-895-AC-54")]
    pub(super) fn admit_prefix_ownership(
        &self,
        scope: &crate::simulation::model::OwnershipScope<'_>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        use crate::simulation::model::{own_reference, own_value};
        scope.visit()?;
        scope.owned(1)?; // top-level transition row
        if let Some(thread) = &self.thread {
            thread.admit_prefix_ownership(scope)?;
        }
        scope.optional_text(|| self.node.as_deref())?;
        self.members.admit_prefix_ownership(scope)?;
        if let Some(value) = &self.binder_record {
            own_value(value, scope)?;
        }
        if let Some(removed) = &self.removed {
            scope.visit()?;
            scope.text(|| &removed.channel)?;
            scope.text(|| &removed.send)?;
        }
        if let Some(send) = &self.send_record {
            send.admit_prefix_ownership(scope)?;
        }
        if let Some(memory) = &self.memory {
            scope.visit()?;
            scope.text(|| &memory.0)?;
        }
        if let Some(actor) = &self.actor {
            scope.visit()?;
            scope.text(|| &actor.role)?;
            own_reference(&actor.object, scope)?;
        }
        scope.vector(&self.visibility_reads, |read| {
            scope.visit()?;
            scope.bytes(&read.thread)?;
            scope.bytes(&read.location)
        })?;
        scope.vector(&self.accesses, |access| {
            scope.visit()?;
            access.thread.admit_prefix_ownership(scope)?;
            own_location(&access.location, scope)
        })?;
        if let Some(race) = &self.race {
            scope.visit()?;
            own_location(&race.location, scope)?;
            scope.vector(&race.earlier, |earlier| {
                scope.visit()?;
                earlier.thread.admit_prefix_ownership(scope)
            })?;
        }
        scope.vector(&self.children, |path| path.admit_prefix_ownership(scope))?;
        if let Some(flow) = &self.flow {
            scope.visit()?;
            if let Some(key) = &flow.key {
                scope.bytes(key)?;
            }
            scope.bytes(&flow.entry)?;
            if let Some((bytes, _)) = &flow.displaced {
                scope.bytes(bytes)?;
            }
        }
        if let Some(message) = &self.message {
            message.admit_prefix_ownership(scope)?;
        }
        if let Some(delivery) = &self.delivery {
            scope.visit()?;
            delivery.message.admit_prefix_ownership(scope)?;
        }
        if let Some(effect) = &self.business_effect {
            scope.visit()?;
            scope.text(|| &effect.node)?;
            effect.path.admit_prefix_ownership(scope)?;
        }
        Ok(())
    }
}

/// The location owner has only one recursive child, followed without a task
/// allocation. Each Box and enum visit remains separately admitted.
#[implements("FR-895-AC-54")]
pub(super) fn own_location(
    mut value: &crate::simulation::footprint::Location,
    scope: &crate::simulation::model::OwnershipScope<'_>,
) -> Result<(), crate::simulation::model::ModelKeyError> {
    use super::footprint::ProtocolLocation;
    use crate::simulation::footprint::Location;
    use crate::simulation::model::{own_declaration, own_reference};
    loop {
        scope.visit()?;
        let protocol = match value {
            Location::Field { object, field } => {
                own_reference(object, scope)?;
                return own_declaration(field, scope);
            }
            Location::Membership { population, object } => {
                own_declaration(population, scope)?;
                return own_reference(object, scope);
            }
            Location::AnyField { field } => return own_declaration(field, scope),
            Location::AnyMembership { population } => return own_declaration(population, scope),
            Location::Protocol(protocol) => protocol,
        };
        scope.visit()?;
        match protocol {
            ProtocolLocation::Global
            | ProtocolLocation::ScView
            | ProtocolLocation::ScGraph
            | ProtocolLocation::LiveInstances => return Ok(()),
            ProtocolLocation::Control(path)
            | ProtocolLocation::Subtree(path)
            | ProtocolLocation::Buffer(path)
            | ProtocolLocation::View(path) => {
                return path.admit_prefix_ownership(scope);
            }
            ProtocolLocation::Instance(instance) => {
                scope.visit()?;
                instance.parent.admit_prefix_ownership(scope)?;
                return scope.text(|| &instance.node);
            }
            ProtocolLocation::Branch { instance, label } => {
                scope.visit()?;
                instance.parent.admit_prefix_ownership(scope)?;
                scope.text(|| &instance.node)?;
                return scope.text(|| label);
            }
            ProtocolLocation::Binder { node, thread } => {
                scope.text(|| node)?;
                return thread.admit_prefix_ownership(scope);
            }
            ProtocolLocation::Messages(child) | ProtocolLocation::Race(child) => {
                scope.boxed()?;
                value = child;
            }
            ProtocolLocation::Queue { channel, .. } => return scope.text(|| channel),
            ProtocolLocation::Registrations { template, .. } => return scope.text(|| template),
            ProtocolLocation::Registration { key, .. } => return key.admit_prefix_ownership(scope),
            ProtocolLocation::Role { role, .. } => return scope.text(|| role),
        }
    }
}

mod protocol_wire_sealed {
    pub trait Sealed {}
}

/// A built-in protocol codec with an admission-aware original owner route.
/// This is codec capability only, not native origin or occurrence authority.
/// Arbitrary external Encode implementations cannot enter this boundary.
pub trait ProtocolWireEncode: protocol_wire_sealed::Sealed {
    /// Write through the original borrowed field table and supplied writer.
    /// A missing lower capability calls reject before its unadmitted path;
    /// the caller retains the typed cause on its original scope.
    fn encode_protocol_wire_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
        reject: &mut dyn FnMut(&'static str) -> Error,
    ) -> Result<(), Error>;
}
macro_rules! protocol_wire_projection {
    ($($ty:ty),+ $(,)?) => {$(
        impl protocol_wire_sealed::Sealed for $ty {}
        impl ProtocolWireEncode for $ty {
            fn encode_protocol_wire_into<S: Sink + ?Sized>(
                &self, writer: &mut Writer<'_, S>, reject: &mut dyn FnMut(&'static str) -> Error,
            ) -> Result<(), Error> {
                write_projected_admitted(self, writer, &mut EncodeAdmission::Funded(reject))
            }
        }
    )+};
}
protocol_wire_projection!(
    ThreadPath,
    BusinessEffectOccurrence,
    MessageOccurrence,
    DeliveryIdentity,
    RegistrationKey,
    ProtocolTransition,
    SendRecord
);
impl protocol_wire_sealed::Sealed for Enc {}
impl ProtocolWireEncode for Enc {
    fn encode_protocol_wire_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
        reject: &mut dyn FnMut(&'static str) -> Error,
    ) -> Result<(), Error> {
        self.encode_admitted(writer, &mut EncodeAdmission::Funded(reject))
    }
}

impl protocol_wire_sealed::Sealed for filament_exact::NodeKey {}
impl ProtocolWireEncode for filament_exact::NodeKey {
    fn encode_protocol_wire_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
        _: &mut dyn FnMut(&'static str) -> Error,
    ) -> Result<(), Error> {
        fsl_foundation::node_wire::encode_node_key(self, writer)
    }
}
impl protocol_wire_sealed::Sealed for super::recording_view::RecordingRegistrationView<'_> {}
impl ProtocolWireEncode for super::recording_view::RecordingRegistrationView<'_> {
    fn encode_protocol_wire_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
        reject: &mut dyn FnMut(&'static str) -> Error,
    ) -> Result<(), Error> {
        write_projected_admitted(
            &RegistrationIdentity {
                template: self.template(),
                thread: self.thread(),
                ordinal: self.ordinal(),
            },
            writer,
            &mut EncodeAdmission::Funded(reject),
        )
    }
}
