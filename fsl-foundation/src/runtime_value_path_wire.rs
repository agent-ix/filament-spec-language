// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared FR-207 path shape for result and diagnostic transport.
use crate::value_wire::{
    decode_element, encode_element, encoded_element_len, reference_of, spelled,
    validate_element_shape, ValueWireContext, ValueWireError,
};
use alloc::{borrow::ToOwned, boxed::Box, string::String, vec::Vec};
use filament_exact::{NodeKey, NodeKeyView, Origin, PathSegmentView, Role};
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
    pub fn of(occurrence: &OccurrenceKey) -> Self {
        Self {
            node_id: crate::identity_text::node_text(occurrence.node()).unwrap_or_default(),
            role: occurrence.origin().role().as_str().to_owned(),
            ordinal: occurrence.origin().ordinal(),
        }
    }

    /// Read the retained structural occurrence identity.
    pub fn read(self) -> Result<OccurrenceKey, ValueWireError> {
        Ok(OccurrenceKey::new(
            spelled(
                crate::identity_text::node_from_text,
                &self.node_id,
                "node_id",
            )?,
            Origin::new(Role::new(self.role), self.ordinal),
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
        key: Box<RawValue>,
    },
    Reference {
        object: ObjectWire,
    },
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

impl RuntimeValuePathWire {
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
        self.validate_shape()?;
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
    pub fn map_key_wire_bytes(path: &RuntimeValuePath) -> Result<usize, ValueWireError> {
        path.steps.iter().try_fold(0_usize, |total, step| {
            let ValuePathStep::MapKey(key) = step else {
                return Ok(total);
            };
            total
                .checked_add(encoded_element_len(key)?)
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
    pub fn validate_shape(&self) -> Result<(), ValueWireError> {
        match &self.root.subject {
            SubjectWire::Object {
                universe,
                object_type,
                object_identity,
            } => {
                spelled(
                    crate::identity_text::universe_from_text,
                    universe,
                    "universe",
                )?;
                spelled(
                    crate::identity_text::effective_from_text,
                    object_type,
                    "type",
                )?;
                filament_exact::ObjectId::new(object_identity.clone())
                    .map_err(|_| ValueWireError::Empty("object_identity"))?;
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
                    crate::identity_text::universe_from_text,
                    universe,
                    "universe",
                )?;
            }
            SubjectWire::Built { occurrence } => {
                occurrence.clone().read()?;
            }
        }
        for step in &self.steps {
            match step {
                StepWire::Reference { object } => {
                    spelled(
                        crate::identity_text::universe_from_text,
                        &object.universe,
                        "universe",
                    )?;
                    spelled(
                        crate::identity_text::effective_from_text,
                        &object.object_type,
                        "type",
                    )?;
                    filament_exact::ObjectId::new(object.object_identity.clone())
                        .map_err(|_| ValueWireError::Empty("object_identity"))?;
                }
                StepWire::MapKey { key } => {
                    let document = filament_canonical::read(key.get().as_bytes(), u64::MAX)?;
                    validate_element_shape(document.root())?;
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
    pub fn of(path: &RuntimeValuePath) -> Result<Self, ValueWireError> {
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
                        universe: crate::identity_text::universe_text(object.universe())
                            .ok_or(ValueWireError::Shape("universe"))?,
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
                        universe: crate::identity_text::universe_text(universe)
                            .ok_or(ValueWireError::Shape("universe"))?,
                    },
                    ValuePathSubject::Built(occurrence) => SubjectWire::Built {
                        occurrence: OccurrenceWire::of(occurrence),
                    },
                },
            },
            steps: path
                .steps
                .iter()
                .map(|step| {
                    Ok(match step {
                        ValuePathStep::Field(name) => StepWire::Field { name: name.clone() },
                        ValuePathStep::OptionValue => StepWire::OptionValue,
                        ValuePathStep::Member(name) => StepWire::Member { name: name.clone() },
                        ValuePathStep::Index(index) => StepWire::Index { index: *index },
                        ValuePathStep::MapKey(key) => StepWire::MapKey {
                            key: encode_element(key)?,
                        },
                        ValuePathStep::Reference(object) => StepWire::Reference {
                            object: ObjectWire {
                                universe: crate::identity_text::universe_text(object.universe())
                                    .ok_or(ValueWireError::Shape("universe"))?,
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
                    crate::identity_text::universe_from_text,
                    &universe,
                    "universe",
                )?),
                SubjectWire::Built { occurrence } => ValuePathSubject::Built(occurrence.read()?),
            },
            steps: self
                .steps
                .into_iter()
                .map(|step| {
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

/// Count the original path output work recipe.
pub fn path_output_work(path: &RuntimeValuePath) -> Result<u64, ValueWireError> {
    let mut units = 1_usize
        .checked_add(path.observation.authority.len())
        .and_then(|units| units.checked_add(path.observation.identity.len()))
        .ok_or(ValueWireError::PathAdmissionSizeOverflow)?;
    match &path.subject {
        ValuePathSubject::Object(object) => {
            let (universe_text, universe_nodes) =
                node_text_complexity(object.universe().root_type())?;
            let (type_text, type_nodes) = effective_text_complexity(object.object_type())?;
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
            let (text, nodes) = node_text_complexity(universe.root_type())?;
            units = add_path_work(add_path_work(units, text)?, nodes)?;
        }
        ValuePathSubject::Built(occurrence) => {
            let (text, nodes) = node_text_complexity(occurrence.node())?;
            units = add_path_work(add_path_work(units, text)?, nodes)?;
            units = add_path_work(units, occurrence.origin().role().as_str().len())?;
        }
    }
    for step in &path.steps {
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
                    .checked_add(value.retained_bytes())
                    .ok_or(ValueWireError::PathAdmissionSizeOverflow)?;
            }
            ValuePathStep::Reference(object) => {
                let (universe_text, universe_nodes) =
                    node_text_complexity(object.universe().root_type())?;
                let (type_text, type_nodes) = effective_text_complexity(object.object_type())?;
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

fn node_text_complexity(node: &NodeKey) -> Result<(usize, usize), ValueWireError> {
    fn visit(view: NodeKeyView<'_>) -> Result<(usize, usize), ValueWireError> {
        let mut text = view.package().len();
        let mut nodes = 1_usize;
        for segment in view.path() {
            match segment {
                PathSegmentView::Text(segment) => text = add_path_work(text, segment.len())?,
                PathSegmentView::Node(node) => {
                    let (nested_text, nested_nodes) = visit(node)?;
                    text = add_path_work(text, nested_text)?;
                    nodes = add_path_work(nodes, nested_nodes)?;
                }
            }
        }
        Ok((text, nodes))
    }
    visit(node.view())
}

fn effective_text_complexity(
    identity: &filament_exact::EffectiveId,
) -> Result<(usize, usize), ValueWireError> {
    let (text, count) =
        identity
            .owner_chain()
            .iter()
            .try_fold((0_usize, 0_usize), |(text, count), original| {
                Ok::<_, ValueWireError>((
                    add_path_work(
                        add_path_work(text, original.package().len())?,
                        original.node().len(),
                    )?,
                    add_path_work(count, 1)?,
                ))
            })?;
    Ok((text, count))
}

/// Count identity structures retained by path projection.
pub fn path_identity_count(path: &RuntimeValuePath) -> Result<usize, ValueWireError> {
    let mut count = match &path.subject {
        ValuePathSubject::Object(object) => {
            let (_, universe) = node_text_complexity(object.universe().root_type())?;
            let (_, declarations) = effective_text_complexity(object.object_type())?;
            add_path_work(universe, declarations)?
        }
        ValuePathSubject::Invocation { .. } => 1,
        ValuePathSubject::Population(universe) => node_text_complexity(universe.root_type())?.1,
        ValuePathSubject::Built(occurrence) => {
            add_path_work(node_text_complexity(occurrence.node())?.1, 1)?
        }
    };
    for step in &path.steps {
        if let ValuePathStep::Reference(object) = step {
            let (_, universe) = node_text_complexity(object.universe().root_type())?;
            let (_, declarations) = effective_text_complexity(object.object_type())?;
            count = add_path_work(count, add_path_work(universe, declarations)?)?;
        }
    }
    Ok(count)
}

/// Projection keeps native funding failures separate from structural codec refusals.
#[derive(Debug)]
pub enum PathProjectionError<E> {
    /// The original caller or physical funding failure.
    Funding(filament_exact::ValueFundingError<E>),
    /// A structural wire projection refusal.
    Wire(ValueWireError),
}
impl<E> From<ValueWireError> for PathProjectionError<E> {
    fn from(error: ValueWireError) -> Self {
        Self::Wire(error)
    }
}
impl<E> From<filament_exact::ValueFundingError<E>> for PathProjectionError<E> {
    fn from(error: filament_exact::ValueFundingError<E>) -> Self {
        Self::Funding(error)
    }
}

impl RuntimeValuePathWire {
    fn project_materialized<E>(
        path: &RuntimeValuePath,
        before: &mut impl FnMut(filament_exact::ValueFundingRequest) -> Result<(), E>,
    ) -> Result<Self, PathProjectionError<E>> {
        use filament_exact::{ValueFundingError, ValueFundingRequest as Request};
        before(Request::Work { units: 1 }).map_err(ValueFundingError::Policy)?;
        let work = path_output_work(path)?;
        before(Request::Work { units: work }).map_err(ValueFundingError::Policy)?;
        let text = usize::try_from(work)
            .ok()
            .and_then(|n| n.checked_mul(6))
            .ok_or(ValueWireError::PathAdmissionSizeOverflow)?;
        let identities = path_identity_count(path)?;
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
        before(Request::Reserve { bytes: bound }).map_err(ValueFundingError::Policy)?;
        before(Request::InitializePayload {
            retention: filament_exact::ValueRetention::Kept,
            initialized_bytes: bound,
        })
        .map_err(ValueFundingError::Policy)?;
        let keys = Self::map_key_wire_bytes(path)?;
        before(Request::Work {
            units: u64::try_from(keys).map_err(|_| ValueWireError::PathAdmissionSizeOverflow)?,
        })
        .map_err(ValueFundingError::Policy)?;
        before(Request::Reserve { bytes: keys }).map_err(ValueFundingError::Policy)?;
        before(Request::InitializePayload {
            retention: filament_exact::ValueRetention::Kept,
            initialized_bytes: keys,
        })
        .map_err(ValueFundingError::Policy)?;
        Ok(Self::of(path)?)
    }

    /// Materialize a semantic-incomplete path after its owner admits work and copies.
    #[implements("FSpec-FR-331-AC-87", "FR-226-AC-13")]
    pub fn project<E>(
        path: &RuntimeValuePath,
        before: &mut impl FnMut(filament_exact::ValueFundingRequest) -> Result<(), E>,
    ) -> Result<Self, PathProjectionError<E>> {
        let wire = Self::project_materialized(path, before)?;
        wire.validate_semantic_incomplete()?;
        Ok(wire)
    }

    /// Materialize a root-only object path after its owner admits work and copies.
    ///
    /// Protocol witness records use an object root without steps, which is a
    /// distinct valid path shape from semantic-incomplete paths.
    #[implements("FSpec-FR-207-AC-13", "FR-226-AC-13")]
    pub fn project_object_root<E>(
        path: &RuntimeValuePath,
        before: &mut impl FnMut(filament_exact::ValueFundingRequest) -> Result<(), E>,
    ) -> Result<Self, PathProjectionError<E>> {
        if !matches!(&path.subject, ValuePathSubject::Object(_)) || !path.steps.is_empty() {
            return Err(ValueWireError::Shape("object-root path subject or steps").into());
        }
        let wire = Self::project_materialized(path, before)?;
        wire.validate_shape()?;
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
