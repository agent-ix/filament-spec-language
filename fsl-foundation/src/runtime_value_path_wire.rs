// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared FR-207 path shape for result and diagnostic transport.
use crate::identity_text::WireLimits;
use crate::value_wire::{
    decode_element, encode_element, encoded_element_len, reference_of, spelled,
    validate_element_shape, ValueWireContext, ValueWireError,
};
use alloc::{borrow::ToOwned, boxed::Box, string::String, vec::Vec};
use filament_canonical::{Encode, Node, NodeRef, Sink, Writer};
use filament_exact::{NodeKey, Origin, PathSegmentView, Role, Stop, StorageLease};
use filament_semantic_value::{
    provenance::OccurrenceKey,
    value_path::{
        InvocationBinding, InvocationDocumentRef, InvocationIdentity, ObservationIdentity,
        RuntimeValuePath, ValuePathStep, ValuePathSubject,
    },
};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
/// A structural source occurrence and its exact ordinal.
pub struct OccurrenceWire {
    node_id: String,
    role: String,
    #[serde(with = "crate::scalar_wire::runtime_index")]
    ordinal: u64,
}

impl OccurrenceWire {
    /// Preserve the original occurrence identity.
    pub fn of(occurrence: &OccurrenceKey, w: &WireLimits<'_>) -> Result<Self, ValueWireError> {
        Ok(Self {
            node_id: crate::identity_text::node_text(occurrence.node(), w)?,
            role: occurrence.origin().role().as_str().to_owned(),
            ordinal: occurrence.origin().ordinal(),
        })
    }

    /// Read the retained structural occurrence identity.
    pub fn read(self, w: &WireLimits<'_>) -> Result<OccurrenceKey, ValueWireError> {
        let role = Role::construct(self.role, w.bounds, w.storage)?;
        let origin = Origin::construct(role, self.ordinal, w.bounds, w.storage)?;
        Ok(OccurrenceKey::new(
            spelled(
                crate::identity_text::node_from_text(&self.node_id, w),
                "node_id",
            )?,
            origin,
        ))
    }
}

/// FSpec FR-207's `runtime_value` wire form.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RuntimeValuePathWire {
    kind: PathKind,
    root: RootWire,
    steps: Vec<StepWire>,
}

/// Borrowed object-root fields for consumers that compare a closed path
/// against an admitted native reference.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RuntimeValuePathObjectRoot<'a> {
    /// The snapshot authority.
    pub authority: &'a str,
    /// The snapshot identity.
    pub identity: &'a str,
    /// The object's universe identity text.
    pub universe: &'a str,
    /// The object's effective type identity text.
    pub object_type: &'a str,
    /// The object identity.
    pub object_identity: &'a str,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum PathKind {
    RuntimeValue,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RootWire {
    observation: ObservationWire,
    subject: SubjectWire,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ObservationWire {
    authority: String,
    identity: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct InvocationDocumentWire {
    authority: String,
    identity: String,
    revision_namespace: String,
    revision: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
enum InvocationWire {
    Snapshot(ObservationWire),
    Function(InvocationDocumentWire),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag", rename_all = "snake_case", deny_unknown_fields)]
enum SubjectWire {
    Object {
        universe: String,
        #[serde(rename = "type")]
        object_type: String,
        object_identity: String,
    },
    Invocation {
        invocation: InvocationWire,
        binding: InvocationBindingWire,
        #[serde(skip_serializing_if = "Option::is_none")]
        parameter: Option<String>,
    },
    Population {
        universe: String,
    },
    Built {
        occurrence: OccurrenceWire,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum InvocationBindingWire {
    Parameter,
    Result,
    Receiver,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "tag", rename_all = "snake_case", deny_unknown_fields)]
enum StepWire {
    Field {
        name: String,
    },
    OptionValue,
    Member {
        name: String,
    },
    Index {
        #[serde(with = "crate::scalar_wire::runtime_index")]
        index: u64,
    },
    MapKey {
        #[serde(deserialize_with = "deserialize_map_key")]
        key: Box<RawValue>,
    },
    Reference {
        object: ObjectWire,
    },
}

struct CanonicalPathReservation<'a> {
    bounds: &'a filament_exact::Bounds,
    lease: StorageLease,
    stop: Option<Stop>,
}

impl CanonicalPathReservation<'_> {
    fn refused(&mut self, stop: Stop) -> filament_canonical::ReservationDenied {
        self.stop = Some(stop);
        filament_canonical::ReservationDenied
    }
}

impl filament_canonical::Reservation for CanonicalPathReservation<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        let total = self
            .lease
            .bytes()
            .checked_add(filament_exact::length_amount(bytes))
            .ok_or_else(|| {
                self.refused(Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: bytes,
                }))
            })?;
        self.lease.resize(total).map_err(|stop| self.refused(stop))
    }

    fn request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), filament_canonical::ReservationDenied> {
        match request {
            filament_canonical::ReservationRequest::Capacity { bytes } => self.reserve(bytes),
            filament_canonical::ReservationRequest::Work { .. }
            | filament_canonical::ReservationRequest::Initialized { .. } => {
                self.bounds.poll().map_err(|stop| self.refused(stop))
            }
            _ => self.bounds.poll().map_err(|stop| self.refused(stop)),
        }
    }
}

fn deserialize_map_key<'de, D>(decoder: D) -> Result<Box<RawValue>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    Box::<RawValue>::deserialize(decoder)
}

// Wire equality compares the retained canonical element text; native semantic
// key equality remains with the funded RuntimeValuePath comparison owner.
impl PartialEq for StepWire {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Field { name: a }, Self::Field { name: b })
            | (Self::Member { name: a }, Self::Member { name: b }) => a == b,
            (Self::OptionValue, Self::OptionValue) => true,
            (Self::Index { index: a }, Self::Index { index: b }) => a == b,
            (Self::MapKey { key: a }, Self::MapKey { key: b }) => a.get() == b.get(),
            (Self::Reference { object: a }, Self::Reference { object: b }) => a == b,
            _ => false,
        }
    }
}
impl Eq for StepWire {}

/// A declared object identity in a `reference` step.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ObjectWire {
    universe: String,
    #[serde(rename = "type")]
    object_type: String,
    object_identity: String,
}

#[derive(Serialize)]
struct RuntimeIndexWire(#[serde(with = "crate::scalar_wire::runtime_index")] u64);
impl filament_canonical::FixedShape for RuntimeIndexWire {
    const DEPTH: usize = 1;
}

impl RuntimeValuePathWire {
    /// Decode a path directly from an admitted canonical node. Map keys are
    /// handed to the iterative typed-value reader without serde buffering.
    pub(crate) fn read_admitted_node<E>(
        node: NodeRef<'_>,
        keys: ValueWireContext<'_>,
        before: &mut impl FnMut(usize) -> Result<(), E>,
    ) -> Result<RuntimeValuePath, PathProjectionError<E>> {
        let limits = keys.limits();
        limits
            .bounds
            .poll()
            .map_err(ValueWireError::from)
            .map_err(PathProjectionError::Wire)?;
        let [kind, root, steps] = path_object_fields(node, ["kind", "root", "steps"])?;
        if path_node_text(kind)? != "runtime_value" {
            return Err(ValueWireError::Shape("path kind").into());
        }
        let [observation, subject] = path_object_fields(root, ["observation", "subject"])?;
        let [authority, identity] = path_object_fields(observation, ["authority", "identity"])?;
        let authority = path_owned_text(authority, limits, before)?;
        let identity = path_owned_text(identity, limits, before)?;
        let subject = path_read_subject(subject, keys, before)?;
        let Node::Array(mut step_nodes) = steps.node() else {
            return Err(ValueWireError::Shape("path steps").into());
        };
        let mut decoded_steps = Vec::new();
        let step_bytes = step_nodes
            .len()
            .checked_mul(core::mem::size_of::<ValuePathStep>())
            .ok_or(ValueWireError::PathAdmissionSizeOverflow)?;
        before(step_bytes).map_err(PathProjectionError::Admission)?;
        decoded_steps
            .try_reserve_exact(step_nodes.len())
            .map_err(|_| {
                ValueWireError::Stopped(filament_exact::Stop::Physical(
                    filament_exact::PhysicalStop::Allocation {
                        requested_bytes: step_bytes,
                    },
                ))
            })?;
        for step in &mut step_nodes {
            limits.bounds.poll().map_err(ValueWireError::from)?;
            decoded_steps.push(path_read_step(step, keys, before)?);
        }
        Ok(RuntimeValuePath {
            observation: ObservationIdentity {
                authority,
                identity,
            },
            subject,
            steps: decoded_steps,
        })
    }

    /// Write the canonical path while treating map-key JSON as a canonical
    /// value tree. `serde_json::RawValue`'s private marker is not part of the
    /// canonical wire protocol and must never cross this boundary.
    pub(crate) fn write_canonical<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(), ValueWireError> {
        writer.begin_object()?;
        writer.name("kind")?;
        writer.string("runtime_value")?;
        writer.name("root")?;
        writer.begin_object()?;
        writer.name("observation")?;
        writer.begin_object()?;
        writer.name("authority")?;
        writer.string(&self.root.observation.authority)?;
        writer.name("identity")?;
        writer.string(&self.root.observation.identity)?;
        writer.end_object()?;
        writer.name("subject")?;
        self.root.subject.write_canonical(writer)?;
        writer.end_object()?;
        writer.name("steps")?;
        writer.begin_array()?;
        for step in &self.steps {
            step.write_canonical(writer, bounds, storage)?;
        }
        writer.end_array()?;
        Ok(writer.end_object()?)
    }

    /// Borrow the root fields when this path names an object without steps.
    #[implements("FSpec-FR-207-AC-13")]
    pub fn object_root(&self) -> Option<RuntimeValuePathObjectRoot<'_>> {
        if !self.steps.is_empty() {
            return None;
        }
        let SubjectWire::Object {
            universe,
            object_type,
            object_identity,
        } = &self.root.subject
        else {
            return None;
        };
        Some(RuntimeValuePathObjectRoot {
            authority: &self.root.observation.authority,
            identity: &self.root.observation.identity,
            universe,
            object_type,
            object_identity,
        })
    }

    /// Whether this is a root-only object path, as protocol witness records require.
    pub fn is_object_root_without_steps(&self) -> bool {
        matches!(self.root.subject, SubjectWire::Object { .. }) && self.steps.is_empty()
    }

    /// Validate a semantic-incomplete path and its terminal source occurrence.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn validate_semantic_incomplete(&self) -> Result<(), ValueWireError> {
        crate::identity_text::with_shape_limits(|w| self.validate_shape(w))?;
        if self.root.observation.authority.is_empty()
            || self.root.observation.identity.is_empty()
            || !matches!(self.steps.last(), Some(StepWire::Index { .. }))
        {
            return Err(ValueWireError::Shape(
                "semantic-incomplete path root or terminal index",
            ));
        }
        if let SubjectWire::Built { occurrence } = &self.root.subject {
            if !matches!(
                occurrence.role.as_str(),
                "declaration" | "type" | "expression" | "anchor" | "claim" | "generated"
            ) {
                return Err(ValueWireError::Shape("semantic-incomplete occurrence role"));
            }
        }
        Ok(())
    }

    /// Bytes of owned wire structure allocated by `of`, before string payloads.
    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn materialized_structure_bytes(path: &RuntimeValuePath) -> Result<usize, ValueWireError> {
        core::mem::size_of::<Self>()
            .checked_add(
                path.steps
                    .len()
                    .checked_mul(core::mem::size_of::<StepWire>())
                    .ok_or(ValueWireError::PathAdmissionSizeOverflow)?,
            )
            .ok_or(ValueWireError::PathAdmissionSizeOverflow)
    }

    /// Count the canonical MapKey payloads before `of` allocates their RawValue storage.
    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn map_key_wire_bytes(
        path: &RuntimeValuePath,
        w: &WireLimits<'_>,
    ) -> Result<usize, ValueWireError> {
        path.steps.iter().try_fold(0_usize, |total, step| {
            let ValuePathStep::MapKey(key) = step else {
                return Ok(total);
            };
            total
                .checked_add(encoded_element_len(key, w)?)
                .ok_or(ValueWireError::PathAdmissionSizeOverflow)
        })
    }

    /// Count the canonical JSON bytes without retaining a serialized buffer.
    #[cfg(feature = "std")]
    pub fn serialized_len(&self) -> Result<usize, ValueWireError> {
        struct Counter(usize);

        impl std::io::Write for Counter {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                self.0 = self
                    .0
                    .checked_add(bytes.len())
                    .ok_or_else(|| std::io::Error::other("path output size overflow"))?;
                Ok(bytes.len())
            }

            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }

        let mut counter = Counter(0);
        serde_json::to_writer(&mut counter, self)?;
        Ok(counter.0)
    }

    /// Validate the path's package-independent identifiers at strict read.
    pub fn validate_shape(&self, w: &WireLimits<'_>) -> Result<(), ValueWireError> {
        w.bounds.poll()?;
        match &self.root.subject {
            SubjectWire::Object {
                universe,
                object_type,
                object_identity,
            } => {
                spelled(
                    crate::identity_text::universe_from_text(universe, w),
                    "universe",
                )?;
                spelled(
                    crate::identity_text::effective_from_text(object_type, w),
                    "type",
                )?;
                filament_exact::ObjectId::construct(object_identity.clone(), w.bounds, w.storage)
                    .map_err(|stop| match stop {
                    filament_exact::Stop::Semantic(_) => ValueWireError::Empty("object_identity"),
                    other => ValueWireError::Stopped(other),
                })?;
            }
            SubjectWire::Invocation {
                invocation,
                binding,
                parameter,
            } => {
                match invocation {
                    InvocationWire::Snapshot(invocation) => {
                        if invocation.authority.is_empty() {
                            return Err(ValueWireError::Empty("authority"));
                        }
                        if invocation.identity.is_empty() {
                            return Err(ValueWireError::Empty("identity"));
                        }
                    }
                    InvocationWire::Function(invocation) => {
                        if invocation.authority.is_empty() {
                            return Err(ValueWireError::Empty("authority"));
                        }
                        if invocation.identity.is_empty() {
                            return Err(ValueWireError::Empty("identity"));
                        }
                        if invocation.revision_namespace.is_empty() {
                            return Err(ValueWireError::Empty("revision_namespace"));
                        }
                        if invocation.revision.is_empty() {
                            return Err(ValueWireError::Empty("revision"));
                        }
                    }
                }
                match (binding, parameter) {
                    (InvocationBindingWire::Parameter, Some(parameter))
                        if !parameter.is_empty() => {}
                    (InvocationBindingWire::Result | InvocationBindingWire::Receiver, None) => {}
                    (InvocationBindingWire::Parameter, Some(_)) => {
                        return Err(ValueWireError::Empty("parameter"));
                    }
                    _ => return Err(ValueWireError::Shape("invocation_binding")),
                }
            }
            SubjectWire::Population { universe } => {
                spelled(
                    crate::identity_text::universe_from_text(universe, w),
                    "universe",
                )?;
            }
            SubjectWire::Built { occurrence } => {
                occurrence.clone().read(w)?;
            }
        }
        for step in &self.steps {
            w.bounds.poll()?;
            match step {
                StepWire::Reference { object } => {
                    spelled(
                        crate::identity_text::universe_from_text(&object.universe, w),
                        "universe",
                    )?;
                    spelled(
                        crate::identity_text::effective_from_text(&object.object_type, w),
                        "type",
                    )?;
                    filament_exact::ObjectId::construct(
                        object.object_identity.clone(),
                        w.bounds,
                        w.storage,
                    )
                    .map_err(|stop| match stop {
                        filament_exact::Stop::Semantic(_) => {
                            ValueWireError::Empty("object_identity")
                        }
                        other => ValueWireError::Stopped(other),
                    })?;
                }
                StepWire::MapKey { key } => {
                    let document = filament_canonical::read(key.get().as_bytes(), u64::MAX)?;
                    validate_element_shape(document.root(), w)?;
                }
                StepWire::Field { .. }
                | StepWire::OptionValue
                | StepWire::Member { .. }
                | StepWire::Index { .. } => {}
            }
        }
        Ok(())
    }

    #[implements("FSpec-FR-207-AC-13")]
    /// Preserve every native root and ordered traversal step.
    pub fn of(path: &RuntimeValuePath, w: &WireLimits<'_>) -> Result<Self, ValueWireError> {
        w.bounds.poll()?;
        let observation = &path.observation;
        Ok(Self {
            kind: PathKind::RuntimeValue,
            root: RootWire {
                observation: ObservationWire {
                    authority: observation.authority.clone(),
                    identity: observation.identity.clone(),
                },
                subject: match &path.subject {
                    ValuePathSubject::Object(object) => SubjectWire::Object {
                        universe: crate::identity_text::universe_text(object.universe(), w)?,
                        object_type: crate::identity_text::effective_text(object.object_type())
                            .ok_or(ValueWireError::Shape("type"))?,
                        object_identity: object.object().as_str().to_owned(),
                    },
                    ValuePathSubject::Invocation {
                        invocation,
                        binding,
                    } => {
                        let (binding, parameter) = match binding {
                            InvocationBinding::Parameter(parameter) => {
                                (InvocationBindingWire::Parameter, Some(parameter.clone()))
                            }
                            InvocationBinding::Result => (InvocationBindingWire::Result, None),
                            InvocationBinding::Receiver => (InvocationBindingWire::Receiver, None),
                        };
                        let invocation = match invocation {
                            InvocationIdentity::Observation(invocation) => {
                                InvocationWire::Snapshot(ObservationWire {
                                    authority: invocation.authority.clone(),
                                    identity: invocation.identity.clone(),
                                })
                            }
                            InvocationIdentity::Document(invocation) => {
                                InvocationWire::Function(InvocationDocumentWire {
                                    authority: invocation.authority.clone(),
                                    identity: invocation.identity.clone(),
                                    revision_namespace: invocation.revision_namespace.clone(),
                                    revision: invocation.revision.clone(),
                                })
                            }
                        };
                        SubjectWire::Invocation {
                            invocation,
                            binding,
                            parameter,
                        }
                    }
                    ValuePathSubject::Population(universe) => SubjectWire::Population {
                        universe: crate::identity_text::universe_text(universe, w)?,
                    },
                    ValuePathSubject::Built(occurrence) => SubjectWire::Built {
                        occurrence: OccurrenceWire::of(occurrence, w)?,
                    },
                },
            },
            steps: path
                .steps
                .iter()
                .map(|step| {
                    w.bounds.poll()?;
                    Ok(match step {
                        ValuePathStep::Field(name) => StepWire::Field { name: name.clone() },
                        ValuePathStep::OptionValue => StepWire::OptionValue,
                        ValuePathStep::Member(name) => StepWire::Member { name: name.clone() },
                        ValuePathStep::Index(index) => StepWire::Index { index: *index },
                        ValuePathStep::MapKey(key) => StepWire::MapKey {
                            key: encode_element(key, w)?,
                        },
                        ValuePathStep::Reference(object) => StepWire::Reference {
                            object: ObjectWire {
                                universe: crate::identity_text::universe_text(
                                    object.universe(),
                                    w,
                                )?,
                                object_type: crate::identity_text::effective_text(
                                    object.object_type(),
                                )
                                .ok_or(ValueWireError::Shape("type"))?,
                                object_identity: object.object().as_str().to_owned(),
                            },
                        },
                    })
                })
                .collect::<Result<_, ValueWireError>>()?,
        })
    }

    #[implements("FSpec-FR-207-AC-13")]
    /// Reconstruct the path using the admitted value environment.
    pub fn read(self, keys: ValueWireContext<'_>) -> Result<RuntimeValuePath, ValueWireError> {
        let limits = keys.limits();
        let w = &limits;
        w.bounds.poll()?;
        let PathKind::RuntimeValue = self.kind;
        let observation = self.root.observation;
        Ok(RuntimeValuePath {
            observation: ObservationIdentity {
                authority: observation.authority,
                identity: observation.identity,
            },
            subject: match self.root.subject {
                SubjectWire::Object {
                    universe,
                    object_type,
                    object_identity,
                } => ValuePathSubject::Object(reference_of(
                    keys,
                    &universe,
                    &object_type,
                    object_identity,
                )?),
                SubjectWire::Invocation {
                    invocation,
                    binding,
                    parameter,
                } => {
                    let binding = match (binding, parameter) {
                        (InvocationBindingWire::Parameter, Some(parameter)) => {
                            InvocationBinding::Parameter(parameter)
                        }
                        (InvocationBindingWire::Result, None) => InvocationBinding::Result,
                        (InvocationBindingWire::Receiver, None) => InvocationBinding::Receiver,
                        _ => return Err(ValueWireError::Shape("invocation_binding")),
                    };
                    match invocation {
                        InvocationWire::Snapshot(invocation) => ValuePathSubject::Invocation {
                            invocation: InvocationIdentity::Observation(ObservationIdentity {
                                authority: invocation.authority,
                                identity: invocation.identity,
                            }),
                            binding,
                        },
                        InvocationWire::Function(invocation) => ValuePathSubject::Invocation {
                            invocation: InvocationIdentity::Document(InvocationDocumentRef {
                                authority: invocation.authority,
                                identity: invocation.identity,
                                revision_namespace: invocation.revision_namespace,
                                revision: invocation.revision,
                            }),
                            binding,
                        },
                    }
                }
                SubjectWire::Population { universe } => ValuePathSubject::Population(spelled(
                    crate::identity_text::universe_from_text(&universe, w),
                    "universe",
                )?),
                SubjectWire::Built { occurrence } => ValuePathSubject::Built(occurrence.read(w)?),
            },
            steps: self
                .steps
                .into_iter()
                .map(|step| {
                    w.bounds.poll()?;
                    Ok(match step {
                        StepWire::Field { name } => ValuePathStep::Field(name),
                        StepWire::OptionValue => ValuePathStep::OptionValue,
                        StepWire::Member { name } => ValuePathStep::Member(name),
                        StepWire::Index { index } => ValuePathStep::Index(index),
                        StepWire::MapKey { key } => {
                            let document =
                                filament_canonical::read(key.get().as_bytes(), u64::MAX)?;
                            ValuePathStep::MapKey(decode_element(document.root(), keys)?)
                        }
                        StepWire::Reference { object } => ValuePathStep::Reference(reference_of(
                            keys,
                            &object.universe,
                            &object.object_type,
                            object.object_identity,
                        )?),
                    })
                })
                .collect::<Result<_, ValueWireError>>()?,
        })
    }
}

fn path_object_fields<'a, const N: usize>(
    node: NodeRef<'a>,
    expected: [&str; N],
) -> Result<[NodeRef<'a>; N], ValueWireError> {
    let Node::Object(mut members) = node.node() else {
        return Err(ValueWireError::Shape("path object"));
    };
    if members.len() != N {
        return Err(ValueWireError::Shape("path object field count"));
    }
    let mut fields = [node; N];
    for ((field, expected), (name, value)) in fields.iter_mut().zip(expected).zip(&mut members) {
        if name != expected {
            return Err(ValueWireError::Shape("path object member"));
        }
        *field = value;
    }
    Ok(fields)
}

fn path_node_text(node: NodeRef<'_>) -> Result<&str, ValueWireError> {
    match node.node() {
        Node::String(value) => Ok(value),
        _ => Err(ValueWireError::Shape("path text")),
    }
}

fn path_field<'a>(node: NodeRef<'a>, name: &str) -> Result<NodeRef<'a>, ValueWireError> {
    node.get(name)
        .ok_or(ValueWireError::Shape("missing path field"))
}

fn path_owned_text<E>(
    node: NodeRef<'_>,
    limits: WireLimits<'_>,
    before: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<String, PathProjectionError<E>> {
    let text = path_node_text(node)?;
    limits
        .bounds
        .check(
            filament_exact::LimitKind::TextInputBytes,
            filament_exact::length_amount(text.len()),
        )
        .map_err(ValueWireError::from)?;
    before(text.len()).map_err(PathProjectionError::Admission)?;
    let mut retained = String::new();
    retained.try_reserve_exact(text.len()).map_err(|_| {
        ValueWireError::Stopped(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Allocation {
                requested_bytes: text.len(),
            },
        ))
    })?;
    retained.push_str(text);
    Ok(retained)
}

fn path_read_subject<E>(
    node: NodeRef<'_>,
    keys: ValueWireContext<'_>,
    before: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<ValuePathSubject, PathProjectionError<E>> {
    let tag = path_node_text(path_field(node, "tag")?)?;
    let w = keys.limits();
    match tag {
        "object" => {
            path_validate_fields(node, &["object_identity", "tag", "type", "universe"])?;
            let reference = reference_of(
                keys,
                path_node_text(path_field(node, "universe")?)?,
                path_node_text(path_field(node, "type")?)?,
                path_owned_text(path_field(node, "object_identity")?, w, before)?,
            )?;
            Ok(ValuePathSubject::Object(reference))
        }
        "population" => {
            path_validate_fields(node, &["tag", "universe"])?;
            Ok(ValuePathSubject::Population(spelled(
                crate::identity_text::universe_from_text(
                    path_node_text(path_field(node, "universe")?)?,
                    &w,
                ),
                "universe",
            )?))
        }
        "built" => {
            path_validate_fields(node, &["occurrence", "tag"])?;
            let occurrence = path_field(node, "occurrence")?;
            path_validate_fields(occurrence, &["node_id", "ordinal", "role"])?;
            let occurrence = OccurrenceWire {
                node_id: path_owned_text(path_field(occurrence, "node_id")?, w, before)?,
                role: path_owned_text(path_field(occurrence, "role")?, w, before)?,
                ordinal: path_runtime_index(path_field(occurrence, "ordinal")?)?,
            };
            Ok(ValuePathSubject::Built(occurrence.read(&w)?))
        }
        "invocation" => {
            let has_parameter = node.get("parameter").is_some();
            if has_parameter {
                path_validate_fields(node, &["binding", "invocation", "parameter", "tag"])?;
            } else {
                path_validate_fields(node, &["binding", "invocation", "tag"])?;
            }
            let binding = match (
                path_node_text(path_field(node, "binding")?)?,
                node.get("parameter"),
            ) {
                ("parameter", Some(parameter)) => {
                    InvocationBinding::Parameter(path_owned_text(parameter, w, before)?)
                }
                ("result", None) => InvocationBinding::Result,
                ("receiver", None) => InvocationBinding::Receiver,
                _ => return Err(ValueWireError::Shape("invocation binding").into()),
            };
            let invocation = path_field(node, "invocation")?;
            let invocation = if let Some(namespace) = invocation.get("revision_namespace") {
                path_validate_fields(
                    invocation,
                    &["authority", "identity", "revision", "revision_namespace"],
                )?;
                InvocationIdentity::Document(InvocationDocumentRef {
                    authority: path_owned_text(path_field(invocation, "authority")?, w, before)?,
                    identity: path_owned_text(path_field(invocation, "identity")?, w, before)?,
                    revision_namespace: path_owned_text(namespace, w, before)?,
                    revision: path_owned_text(path_field(invocation, "revision")?, w, before)?,
                })
            } else {
                path_validate_fields(invocation, &["authority", "identity"])?;
                InvocationIdentity::Observation(ObservationIdentity {
                    authority: path_owned_text(path_field(invocation, "authority")?, w, before)?,
                    identity: path_owned_text(path_field(invocation, "identity")?, w, before)?,
                })
            };
            Ok(ValuePathSubject::Invocation {
                invocation,
                binding,
            })
        }
        _ => Err(ValueWireError::Shape("path subject tag").into()),
    }
}

fn path_read_step<E>(
    node: NodeRef<'_>,
    keys: ValueWireContext<'_>,
    before: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<ValuePathStep, PathProjectionError<E>> {
    let w = keys.limits();
    let tag = path_node_text(path_field(node, "tag")?)?;
    match tag {
        "field" => {
            path_validate_fields(node, &["name", "tag"])?;
            Ok(ValuePathStep::Field(path_owned_text(
                path_field(node, "name")?,
                w,
                before,
            )?))
        }
        "member" => {
            path_validate_fields(node, &["name", "tag"])?;
            Ok(ValuePathStep::Member(path_owned_text(
                path_field(node, "name")?,
                w,
                before,
            )?))
        }
        "option_value" => {
            path_validate_fields(node, &["tag"])?;
            Ok(ValuePathStep::OptionValue)
        }
        "index" => {
            path_validate_fields(node, &["index", "tag"])?;
            Ok(ValuePathStep::Index(path_runtime_index(path_field(
                node, "index",
            )?)?))
        }
        "map_key" => {
            path_validate_fields(node, &["key", "tag"])?;
            Ok(ValuePathStep::MapKey(crate::value_wire::decode_element(
                path_field(node, "key")?,
                keys,
            )?))
        }
        "reference" => {
            path_validate_fields(node, &["object", "tag"])?;
            let object = path_field(node, "object")?;
            path_validate_fields(object, &["object_identity", "type", "universe"])?;
            Ok(ValuePathStep::Reference(reference_of(
                keys,
                path_node_text(path_field(object, "universe")?)?,
                path_node_text(path_field(object, "type")?)?,
                path_owned_text(path_field(object, "object_identity")?, w, before)?,
            )?))
        }
        _ => Err(ValueWireError::Shape("path step tag").into()),
    }
}

fn path_validate_fields(node: NodeRef<'_>, expected: &[&str]) -> Result<(), ValueWireError> {
    let Node::Object(mut members) = node.node() else {
        return Err(ValueWireError::Shape("path object"));
    };
    if members.len() != expected.len() {
        return Err(ValueWireError::Shape("path object field count"));
    }
    for expected in expected {
        let Some((name, _)) = members.next() else {
            return Err(ValueWireError::Shape("path object member"));
        };
        if name != *expected {
            return Err(ValueWireError::Shape("path object member"));
        }
    }
    Ok(())
}

fn path_runtime_index(node: NodeRef<'_>) -> Result<u64, ValueWireError> {
    match node.node() {
        Node::Number(number) => number
            .text()
            .parse::<u64>()
            .ok()
            .filter(|value| *value <= 9_007_199_254_740_991)
            .ok_or(ValueWireError::Integer("path index")),
        Node::String(text) => text
            .parse::<u64>()
            .ok()
            .filter(|value| *value > 9_007_199_254_740_991 && value.to_string() == text)
            .ok_or(ValueWireError::Integer("path index")),
        _ => Err(ValueWireError::Shape("path index")),
    }
}

impl SubjectWire {
    fn write_canonical<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), ValueWireError> {
        writer.begin_object()?;
        match self {
            Self::Object {
                universe,
                object_type,
                object_identity,
            } => {
                writer.name("object_identity")?;
                writer.string(object_identity)?;
                writer.name("tag")?;
                writer.string("object")?;
                writer.name("type")?;
                writer.string(object_type)?;
                writer.name("universe")?;
                writer.string(universe)?;
            }
            Self::Invocation {
                invocation,
                binding,
                parameter,
            } => {
                writer.name("binding")?;
                writer.string(match binding {
                    InvocationBindingWire::Parameter => "parameter",
                    InvocationBindingWire::Result => "result",
                    InvocationBindingWire::Receiver => "receiver",
                })?;
                writer.name("invocation")?;
                match invocation {
                    InvocationWire::Snapshot(snapshot) => {
                        writer.begin_object()?;
                        writer.name("authority")?;
                        writer.string(&snapshot.authority)?;
                        writer.name("identity")?;
                        writer.string(&snapshot.identity)?;
                        writer.end_object()?;
                    }
                    InvocationWire::Function(function) => {
                        writer.begin_object()?;
                        writer.name("authority")?;
                        writer.string(&function.authority)?;
                        writer.name("identity")?;
                        writer.string(&function.identity)?;
                        writer.name("revision")?;
                        writer.string(&function.revision)?;
                        writer.name("revision_namespace")?;
                        writer.string(&function.revision_namespace)?;
                        writer.end_object()?;
                    }
                }
                writer.name("tag")?;
                writer.string("invocation")?;
                if let Some(parameter) = parameter {
                    writer.name("parameter")?;
                    writer.string(parameter)?;
                }
            }
            Self::Population { universe } => {
                writer.name("tag")?;
                writer.string("population")?;
                writer.name("universe")?;
                writer.string(universe)?;
            }
            Self::Built { occurrence } => {
                writer.name("occurrence")?;
                writer.begin_object()?;
                writer.name("node_id")?;
                writer.string(&occurrence.node_id)?;
                writer.name("ordinal")?;
                writer.serialize(&RuntimeIndexWire(occurrence.ordinal))?;
                writer.name("role")?;
                writer.string(&occurrence.role)?;
                writer.end_object()?;
                writer.name("tag")?;
                writer.string("built")?;
            }
        }
        Ok(writer.end_object()?)
    }
}

impl StepWire {
    fn write_canonical<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(), ValueWireError> {
        writer.begin_object()?;
        match self {
            Self::Field { name } => {
                writer.name("name")?;
                writer.string(name)?;
                writer.name("tag")?;
                writer.string("field")?;
            }
            Self::OptionValue => {
                writer.name("tag")?;
                writer.string("option_value")?;
            }
            Self::Member { name } => {
                writer.name("name")?;
                writer.string(name)?;
                writer.name("tag")?;
                writer.string("member")?;
            }
            Self::Index { index } => {
                writer.name("index")?;
                writer.serialize(&RuntimeIndexWire(*index))?;
                writer.name("tag")?;
                writer.string("index")?;
            }
            Self::MapKey { key } => {
                writer.name("key")?;
                let mut reservation = CanonicalPathReservation {
                    bounds,
                    lease: storage.reserve(0)?,
                    stop: None,
                };
                let document = filament_canonical::read_exact_with_reservation(
                    key.get().as_bytes(),
                    u64::MAX,
                    &mut reservation,
                )
                .map_err(|error| {
                    if let Some(stop) = reservation.stop.take() {
                        return ValueWireError::Stopped(stop);
                    }
                    match error {
                        filament_canonical::ReadError::Allocation { requested } => {
                            ValueWireError::Stopped(Stop::Physical(
                                filament_exact::PhysicalStop::Allocation {
                                    requested_bytes: requested,
                                },
                            ))
                        }
                        other => ValueWireError::Read(other),
                    }
                })?;
                document.root().encode_into(writer)?;
                writer.name("tag")?;
                writer.string("map_key")?;
            }
            Self::Reference { object } => {
                writer.name("object")?;
                writer.begin_object()?;
                writer.name("object_identity")?;
                writer.string(&object.object_identity)?;
                writer.name("type")?;
                writer.string(&object.object_type)?;
                writer.name("universe")?;
                writer.string(&object.universe)?;
                writer.end_object()?;
                writer.name("tag")?;
                writer.string("reference")?;
            }
        }
        Ok(writer.end_object()?)
    }
}

/// Count the original path output work recipe.
pub fn path_output_work(
    path: &RuntimeValuePath,
    w: &WireLimits<'_>,
) -> Result<u64, ValueWireError> {
    w.bounds.poll()?;
    let mut units = 1_usize
        .checked_add(path.observation.authority.len())
        .and_then(|units| units.checked_add(path.observation.identity.len()))
        .ok_or(ValueWireError::PathAdmissionSizeOverflow)?;
    match &path.subject {
        ValuePathSubject::Object(object) => {
            let (universe_text, universe_nodes) =
                node_text_complexity(object.universe().root_type(), w)?;
            let (type_text, type_nodes) = effective_text_complexity(object.object_type(), w)?;
            units = add_path_work(units, universe_text)?;
            units = add_path_work(units, type_text)?;
            units = add_path_work(units, object.object().as_str().len())?;
            units = add_path_work(units, universe_nodes.saturating_add(type_nodes))?;
        }
        ValuePathSubject::Invocation {
            invocation,
            binding,
        } => {
            let add_identity = |units, authority: &str, identity: &str| {
                add_path_work(add_path_work(units, authority.len())?, identity.len())
            };
            units = match invocation {
                InvocationIdentity::Observation(identity) => {
                    add_identity(units, &identity.authority, &identity.identity)?
                }
                InvocationIdentity::Document(identity) => {
                    let units = add_identity(units, &identity.authority, &identity.identity)?;
                    add_path_work(
                        add_path_work(units, identity.revision_namespace.len())?,
                        identity.revision.len(),
                    )?
                }
            };
            if let InvocationBinding::Parameter(parameter) = binding {
                units = add_path_work(units, parameter.len())?;
            }
        }
        ValuePathSubject::Population(universe) => {
            let (text, nodes) = node_text_complexity(universe.root_type(), w)?;
            units = add_path_work(add_path_work(units, text)?, nodes)?;
        }
        ValuePathSubject::Built(occurrence) => {
            let (text, nodes) = node_text_complexity(occurrence.node(), w)?;
            units = add_path_work(add_path_work(units, text)?, nodes)?;
            units = add_path_work(units, occurrence.origin().role().as_str().len())?;
        }
    }
    for step in &path.steps {
        w.bounds.poll()?;
        units = units
            .checked_add(1)
            .ok_or(ValueWireError::PathAdmissionSizeOverflow)?;
        match step {
            ValuePathStep::Field(name) | ValuePathStep::Member(name) => {
                units = units
                    .checked_add(name.len())
                    .ok_or(ValueWireError::PathAdmissionSizeOverflow)?;
            }
            ValuePathStep::OptionValue | ValuePathStep::Index(_) => {}
            ValuePathStep::MapKey(value) => {
                units = units
                    .checked_add(value.checked_retained_bytes(w.bounds, w.storage)?)
                    .ok_or(ValueWireError::PathAdmissionSizeOverflow)?;
            }
            ValuePathStep::Reference(object) => {
                let (universe_text, universe_nodes) =
                    node_text_complexity(object.universe().root_type(), w)?;
                let (type_text, type_nodes) = effective_text_complexity(object.object_type(), w)?;
                units = add_path_work(units, universe_text)?;
                units = add_path_work(units, type_text)?;
                units = add_path_work(units, object.object().as_str().len())?;
                units = add_path_work(units, universe_nodes.saturating_add(type_nodes))?;
            }
        }
    }
    u64::try_from(units).map_err(|_| ValueWireError::PathAdmissionSizeOverflow)
}

fn add_path_work(units: usize, amount: usize) -> Result<usize, ValueWireError> {
    units
        .checked_add(amount)
        .ok_or(ValueWireError::PathAdmissionSizeOverflow)
}

fn node_text_complexity(
    node: &NodeKey,
    w: &WireLimits<'_>,
) -> Result<(usize, usize), ValueWireError> {
    let mut pending = alloc::vec![node.view()];
    let mut text = 0_usize;
    let mut nodes = 0_usize;
    while let Some(view) = pending.pop() {
        w.bounds.poll()?;
        text = add_path_work(text, view.package().len())?;
        nodes = add_path_work(nodes, 1)?;
        for segment in view.path() {
            w.bounds.poll()?;
            match segment {
                PathSegmentView::Text(segment) => text = add_path_work(text, segment.len())?,
                PathSegmentView::Node(node) => pending.push(node),
            }
        }
    }
    Ok((text, nodes))
}

fn effective_text_complexity(
    identity: &filament_exact::EffectiveId,
    w: &WireLimits<'_>,
) -> Result<(usize, usize), ValueWireError> {
    let mut text = 0_usize;
    let mut count = 0_usize;
    for original in identity.owner_chain() {
        w.bounds.poll()?;
        text = add_path_work(
            add_path_work(text, original.package().len())?,
            original.node().len(),
        )?;
        count = add_path_work(count, 1)?;
    }
    Ok((text, count))
}

/// Count identity structures retained by path projection.
pub fn path_identity_count(
    path: &RuntimeValuePath,
    w: &WireLimits<'_>,
) -> Result<usize, ValueWireError> {
    w.bounds.poll()?;
    let mut count = match &path.subject {
        ValuePathSubject::Object(object) => {
            let (_, universe) = node_text_complexity(object.universe().root_type(), w)?;
            let (_, declarations) = effective_text_complexity(object.object_type(), w)?;
            add_path_work(universe, declarations)?
        }
        ValuePathSubject::Invocation { .. } => 1,
        ValuePathSubject::Population(universe) => node_text_complexity(universe.root_type(), w)?.1,
        ValuePathSubject::Built(occurrence) => {
            add_path_work(node_text_complexity(occurrence.node(), w)?.1, 1)?
        }
    };
    for step in &path.steps {
        w.bounds.poll()?;
        if let ValuePathStep::Reference(object) = step {
            let (_, universe) = node_text_complexity(object.universe().root_type(), w)?;
            let (_, declarations) = effective_text_complexity(object.object_type(), w)?;
            count = add_path_work(count, add_path_work(universe, declarations)?)?;
        }
    }
    Ok(count)
}

/// Projection keeps the owner's admission failure separate from structural codec refusals.
#[derive(Debug)]
pub enum PathProjectionError<E> {
    /// The caller's byte admission refused, unchanged.
    Admission(E),
    /// A structural wire projection refusal.
    Wire(ValueWireError),
}
impl<E> From<ValueWireError> for PathProjectionError<E> {
    fn from(error: ValueWireError) -> Self {
        Self::Wire(error)
    }
}

impl RuntimeValuePathWire {
    fn project_materialized<E>(
        path: &RuntimeValuePath,
        w: &WireLimits<'_>,
        before: &mut impl FnMut(usize) -> Result<(), E>,
    ) -> Result<Self, PathProjectionError<E>> {
        let work = path_output_work(path, w)?;
        let text = usize::try_from(work)
            .ok()
            .and_then(|n| n.checked_mul(6))
            .ok_or(ValueWireError::PathAdmissionSizeOverflow)?;
        let identities = path_identity_count(path, w)?;
        let structures = path
            .steps
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_add(identities))
            .and_then(|n| n.checked_mul(64))
            .ok_or(ValueWireError::PathAdmissionSizeOverflow)?;
        let bound = Self::materialized_structure_bytes(path)?
            .checked_add(text)
            .and_then(|n| n.checked_add(structures))
            .and_then(|n| n.checked_add(path.steps.len().checked_add(1)?.checked_mul(256)?))
            .ok_or(ValueWireError::PathAdmissionSizeOverflow)?;
        before(bound).map_err(PathProjectionError::Admission)?;
        let keys = Self::map_key_wire_bytes(path, w)?;
        before(keys).map_err(PathProjectionError::Admission)?;
        Ok(Self::of(path, w)?)
    }

    /// Materialize a semantic-incomplete path after its owner admits the retained bytes.
    #[implements("FSpec-FR-331-AC-87", "FR-226-AC-13")]
    pub fn project<E>(
        path: &RuntimeValuePath,
        w: &WireLimits<'_>,
        before: &mut impl FnMut(usize) -> Result<(), E>,
    ) -> Result<Self, PathProjectionError<E>> {
        let wire = Self::project_materialized(path, w, before)?;
        wire.validate_semantic_incomplete()?;
        Ok(wire)
    }

    /// Materialize a root-only object path after its owner admits the retained bytes.
    ///
    /// Protocol witness records use an object root without steps, which is a
    /// distinct valid path shape from semantic-incomplete paths.
    #[implements("FSpec-FR-207-AC-13", "FR-226-AC-13")]
    pub fn project_object_root<E>(
        path: &RuntimeValuePath,
        w: &WireLimits<'_>,
        before: &mut impl FnMut(usize) -> Result<(), E>,
    ) -> Result<Self, PathProjectionError<E>> {
        if !matches!(&path.subject, ValuePathSubject::Object(_)) || !path.steps.is_empty() {
            return Err(ValueWireError::Shape("object-root path subject or steps").into());
        }
        let wire = Self::project_materialized(path, w, before)?;
        crate::identity_text::with_shape_limits(|w| wire.validate_shape(w))?;
        if !wire.is_object_root_without_steps() {
            return Err(ValueWireError::Shape("object-root wire subject or steps").into());
        }
        Ok(wire)
    }
}

impl RuntimeValuePathWire {
    /// Retained wire payload without serializing or cloning it.
    pub fn retained_bytes(&self) -> u128 {
        fn object(v: &ObjectWire) -> usize {
            v.universe.len() + v.object_type.len() + v.object_identity.len()
        }
        let mut bytes = (core::mem::size_of::<Self>() as u128)
            + (self.steps.len() as u128) * (core::mem::size_of::<StepWire>() as u128)
            + (self.root.observation.authority.len() + self.root.observation.identity.len())
                as u128;
        bytes += match &self.root.subject {
            SubjectWire::Object {
                universe,
                object_type,
                object_identity,
            } => (universe.len() + object_type.len() + object_identity.len()) as u128,
            SubjectWire::Invocation {
                invocation,
                parameter,
                ..
            } => {
                let identity = match invocation {
                    InvocationWire::Snapshot(v) => v.authority.len() + v.identity.len(),
                    InvocationWire::Function(v) => {
                        v.authority.len()
                            + v.identity.len()
                            + v.revision_namespace.len()
                            + v.revision.len()
                    }
                };
                (identity + parameter.as_ref().map_or(0, String::len)) as u128
            }
            SubjectWire::Population { universe } => universe.len() as u128,
            SubjectWire::Built { occurrence } => {
                (occurrence.node_id.len() + occurrence.role.len()) as u128
            }
        };
        for step in &self.steps {
            bytes += match step {
                StepWire::Field { name } | StepWire::Member { name } => name.len() as u128,
                StepWire::MapKey { key } => key.get().len() as u128,
                StepWire::Reference { object: v } => object(v) as u128,
                StepWire::Index { .. } | StepWire::OptionValue => 0,
            };
        }
        bytes
    }
}
