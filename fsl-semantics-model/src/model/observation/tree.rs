// SPDX-License-Identifier: AGPL-3.0-or-later
//! The observation reader's view of a document read by `filament-canonical`'s
//! shared reader (FR-261): `filament_canonical::NodeRef` with the accessors the
//! document checks use, and the FR-106 value form read from it on an
//! explicit heap stack.
//!
//! The reader's arena keeps object members in the document's own order,
//! which FR-106's admission-order rule ("naming the first [unknown member]
//! in document order") needs, and refuses a repeated member name, so a
//! member is found by name alone. Nothing here recurses with the document's
//! depth.

use filament_canonical::{Node, NodeRef};
use filament_exact::CollectionKind;
use ix_trace_rs::implements;

use super::{
    collection_kind_of_tag, NativeKind, NativeObject, PopulationKey, RawNativeKind, RawNode,
    SelectedObject, SnapshotValue,
};

/// One value of a document read by `filament-canonical`.
#[derive(Clone, Copy, Debug)]
pub(super) struct Json<'d>(NodeRef<'d>);

/// The members of one object of a document, in document order.
#[derive(Clone, Copy, Debug)]
pub(super) struct Object<'d>(NodeRef<'d>);

impl<'d> Json<'d> {
    /// The document's top-level value.
    pub(super) fn of(node: NodeRef<'d>) -> Self {
        Self(node)
    }

    /// This value's members, or `None` when it is not an object.
    pub(super) fn as_object(self) -> Option<Object<'d>> {
        matches!(self.0.node(), Node::Object(_)).then_some(Object(self.0))
    }

    /// This value's elements, or `None` when it is not an array.
    pub(super) fn as_array(self) -> Option<impl ExactSizeIterator<Item = Json<'d>>> {
        match self.0.node() {
            Node::Array(items) => Some(items.map(Json)),
            _ => None,
        }
    }

    /// This value as a string, or `None` when it is not one.
    pub(super) fn as_str(self) -> Option<&'d str> {
        match self.0.node() {
            Node::String(text) => Some(text),
            _ => None,
        }
    }

    /// This value as a bool, or `None` when it is not one.
    pub(super) fn as_bool(self) -> Option<bool> {
        match self.0.node() {
            Node::Bool(value) => Some(value),
            _ => None,
        }
    }

    /// Whether this value is JSON `null`.
    pub(super) fn is_null(self) -> bool {
        matches!(self.0.node(), Node::Null)
    }
}

impl<'d> Object<'d> {
    /// The members, in document order. `Json::as_object` is the only
    /// constructor, so this is never empty for want of an object.
    fn members(self) -> impl Iterator<Item = (&'d str, NodeRef<'d>)> {
        match self.0.node() {
            Node::Object(members) => Some(members),
            _ => None,
        }
        .into_iter()
        .flatten()
    }

    /// The value of member `name`.
    pub(super) fn member(self, name: &str) -> Option<Json<'d>> {
        self.0.get(name).map(Json)
    }

    /// Whether a member named `name` is present.
    pub(super) fn contains_key(self, name: &str) -> bool {
        self.member(name).is_some()
    }

    /// The members as `(name, value)`, in document order.
    pub(super) fn iter(self) -> impl Iterator<Item = (&'d str, Json<'d>)> {
        self.members().map(|(name, value)| (name, Json(value)))
    }

    /// The member names, in document order.
    pub(super) fn keys(self) -> impl Iterator<Item = &'d str> {
        self.iter().map(|(name, _)| name)
    }
}

/// Push `node` into the arena and return its index.
fn push(nodes: &mut Vec<RawNode>, node: RawNode) -> usize {
    nodes.push(node);
    nodes.len() - 1
}

/// The charge `read_raw_value` makes for each value form it reads: it runs
/// once per form, as the tree is walked, so a document is refused at the
/// first form past a limit and the walk never outruns it.
type StepVisit<'c, E> = &'c mut dyn FnMut() -> Result<(), E>;

/// Read one FR-106 value form from `json`, or `Ok(None)` when it is neither a
/// native payload object nor one of the tagged shapes. Defective object
/// envelopes retain their member names for declared collection admission.
/// This is a wire-reading edge (ADR-012 §9), converting
/// each value's tag to a closed form once, here. The tree is walked from an
/// explicit heap stack, so a value of any depth reads in constant native
/// stack; `charge` runs once per value form read (`observation.values`),
/// and its refusal stops the read.
///
/// # Errors
///
/// Whatever `charge` returns.
#[implements("FR-106-AC-84")]
#[ix_trace_rs::string_edge]
pub(super) fn read_raw_value<E>(
    json: Json<'_>,
    charge: StepVisit<'_, E>,
) -> Result<Option<SnapshotValue>, E> {
    /// A form whose payload is still being read.
    enum Open {
        /// `{"present": <value>}`, waiting for its payload.
        Present,
        /// `{"sequence" | "set" | "bag" | "ordered-set": [...]}`, waiting
        /// for `remaining` more items.
        Collection {
            kind: CollectionKind,
            remaining: usize,
            items: Vec<usize>,
        },
        /// `{"record": {"type": .., "fields": {..}}}`, waiting for the
        /// values of `names[items.len()..]`, its field names in document
        /// order.
        Record {
            type_identity: String,
            names: Vec<String>,
            items: Vec<usize>,
            extra_member: bool,
        },
        /// A tuple payload, awaiting its position values.
        Tuple {
            type_identity: Option<String>,
            extra_member: bool,
            invalid_components: bool,
            invalid_type: bool,
            remaining: usize,
            items: Vec<usize>,
        },
        /// A union payload with components, awaiting those values.
        Variant {
            type_identity: Option<String>,
            case: Option<String>,
            extra_member: bool,
            invalid_components: bool,
            invalid_type: bool,
            invalid_case: bool,
            remaining: usize,
            items: Vec<usize>,
        },
    }
    // The arena every form is pushed into, as each completes.
    let mut nodes: Vec<RawNode> = Vec::new();
    // Each open form, outermost first.
    let mut open: Vec<Open> = Vec::new();
    // Payloads still to read: the form to read next is last.
    let mut pending: Vec<Json<'_>> = vec![json];
    // The node of the form that just completed.
    let mut finished: Option<usize> = None;
    loop {
        // Close every form that has all its payloads.
        while let Some(done) = finished.take() {
            match open.pop() {
                None => return Ok(Some(SnapshotValue::from_arena(nodes, done))),
                Some(Open::Present) => {
                    nodes.push(RawNode::Present(done));
                    finished = Some(nodes.len() - 1);
                }
                Some(Open::Record {
                    type_identity,
                    names,
                    mut items,
                    extra_member,
                }) => {
                    items.push(done);
                    if items.len() == names.len() {
                        nodes.push(RawNode::Record {
                            type_identity,
                            fields: names.into_iter().zip(items).collect(),
                            extra_member,
                        });
                        finished = Some(nodes.len() - 1);
                    } else {
                        open.push(Open::Record {
                            type_identity,
                            names,
                            items,
                            extra_member,
                        });
                    }
                }
                Some(Open::Collection {
                    kind,
                    remaining,
                    mut items,
                }) => {
                    items.push(done);
                    if remaining == 1 {
                        nodes.push(RawNode::Collection { kind, items });
                        finished = Some(nodes.len() - 1);
                    } else {
                        open.push(Open::Collection {
                            kind,
                            remaining: remaining - 1,
                            items,
                        });
                    }
                }
                Some(Open::Tuple {
                    type_identity,
                    extra_member,
                    invalid_components,
                    invalid_type,
                    remaining,
                    mut items,
                }) => {
                    items.push(done);
                    if remaining == 1 {
                        nodes.push(RawNode::Tuple {
                            type_identity,
                            components: Some(items),
                            extra_member,
                            invalid_components,
                            invalid_type,
                        });
                        finished = Some(nodes.len() - 1);
                    } else {
                        open.push(Open::Tuple {
                            type_identity,
                            extra_member,
                            invalid_components,
                            invalid_type,
                            remaining: remaining - 1,
                            items,
                        });
                    }
                }
                Some(Open::Variant {
                    type_identity,
                    case,
                    extra_member,
                    invalid_components,
                    invalid_type,
                    invalid_case,
                    remaining,
                    mut items,
                }) => {
                    items.push(done);
                    if remaining == 1 {
                        nodes.push(RawNode::Variant {
                            type_identity,
                            case,
                            extra_member,
                            components: Some(items),
                            invalid_components,
                            invalid_type,
                            invalid_case,
                        });
                        finished = Some(nodes.len() - 1);
                    } else {
                        open.push(Open::Variant {
                            type_identity,
                            case,
                            extra_member,
                            invalid_components,
                            invalid_type,
                            invalid_case,
                            remaining: remaining - 1,
                            items,
                        });
                    }
                }
            }
        }
        let Some(next) = pending.pop() else {
            return Ok(None);
        };
        charge()?;
        let Some(object) = next.as_object() else {
            // The enclosing collection's length must be checked before
            // this element's kind (FR-144-AC-18, FR-106-AC-60).
            finished = Some(push(&mut nodes, RawNode::NonObject));
            continue;
        };
        // Keep defective collection envelopes for the declared-kind check.
        // Do not read their elements: envelope defects precede the bound
        // and every element defect (FR-106-AC-66/68/69).
        let count = object.iter().count();
        let collection = object
            .iter()
            .find(|(name, _)| collection_kind_of_tag(name).is_some());
        // A payload object (one with a `kind` member) is judged in the
        // native payload order, never as a collection envelope.
        let payload_object = object.contains_key("kind");
        if (!payload_object
            && collection.is_some_and(|(_, payload)| count != 1 || payload.as_array().is_none()))
            || (count != 1 && !payload_object)
        {
            finished = Some(push(
                &mut nodes,
                RawNode::ObjectMembers(object.keys().map(str::to_owned).collect()),
            ));
            continue;
        }
        // FR-106's native payload objects carry their kind as a member beside
        // the payload, not as the single tag the other forms use. They are
        // kept as read, every defect included, so admission judges them in
        // the native payload order.
        if object.member("kind").is_some() {
            finished = Some(push(
                &mut nodes,
                RawNode::Native(native_object(object, false)),
            ));
            continue;
        }
        let mut members = object.iter();
        let (Some((tag, payload)), None) = (members.next(), members.next()) else {
            return Ok(None);
        };
        match tag {
            "boolean" => match payload.as_bool() {
                Some(value) => finished = Some(push(&mut nodes, RawNode::Boolean(value))),
                None => return Ok(None),
            },
            "integer" => match payload.as_str() {
                Some(spelling) => {
                    finished = Some(push(&mut nodes, RawNode::Integer(spelling.to_owned())));
                }
                None => return Ok(None),
            },
            // FR-106 line 107 spells this tag's payload `{}`, not any value
            // (SR-750 FND-013): an object with any member, or a non-object
            // payload, is not this shape at all.
            "absent" => match payload.as_object() {
                Some(empty) if empty.iter().next().is_none() => {
                    finished = Some(push(&mut nodes, RawNode::Absent));
                }
                _ => return Ok(None),
            },
            "present" => {
                open.push(Open::Present);
                pending.push(payload);
            }
            "reference" => {
                let Some(reference) = payload.as_object() else {
                    return Ok(None);
                };
                let (Some(population), Some(key)) = (
                    reference.member("population").and_then(Json::as_str),
                    reference.member("key").and_then(Json::as_str),
                ) else {
                    return Ok(None);
                };
                finished = Some(push(
                    &mut nodes,
                    RawNode::Reference(SelectedObject {
                        population: PopulationKey::decode(population.to_owned()),
                        key: key.to_owned(),
                    }),
                ));
            }
            "sequence" | "set" | "bag" | "ordered-set" => {
                let Some(kind) = collection_kind_of_tag(tag) else {
                    return Ok(None);
                };
                let Some(items) = payload.as_array() else {
                    return Ok(None);
                };
                let count = items.len();
                if count == 0 {
                    finished = Some(push(
                        &mut nodes,
                        RawNode::Collection {
                            kind,
                            items: Vec::new(),
                        },
                    ));
                } else {
                    open.push(Open::Collection {
                        kind,
                        remaining: count,
                        items: Vec::with_capacity(count),
                    });
                    // Pushed last-first, so the first item reads first.
                    let elements: Vec<Json<'_>> = items.collect();
                    pending.extend(elements.into_iter().rev());
                }
            }
            "record" => {
                let Some(payload) = payload.as_object() else {
                    return Ok(None);
                };
                let (Some(type_identity), Some(fields)) = (
                    payload.member("type").and_then(Json::as_str),
                    payload.member("fields").and_then(Json::as_object),
                ) else {
                    return Ok(None);
                };
                let members: Vec<(&str, Json<'_>)> = fields.iter().collect();
                let extra_member = payload
                    .keys()
                    .any(|name| !matches!(name, "type" | "fields"));
                if members.is_empty() {
                    finished = Some(push(
                        &mut nodes,
                        RawNode::Record {
                            type_identity: type_identity.to_owned(),
                            fields: Vec::new(),
                            extra_member,
                        },
                    ));
                } else {
                    open.push(Open::Record {
                        type_identity: type_identity.to_owned(),
                        names: members.iter().map(|(name, _)| (*name).to_owned()).collect(),
                        items: Vec::with_capacity(members.len()),
                        extra_member,
                    });
                    // Pushed last-first, so the first field reads first.
                    pending.extend(members.into_iter().rev().map(|(_, value)| value));
                }
            }
            "tuple" => {
                let Some(payload) = payload.as_object() else {
                    finished = Some(push(&mut nodes, RawNode::NonObject));
                    continue;
                };
                let mut type_identity = None;
                let mut invalid_type = false;
                let mut components = None;
                let mut invalid_components = false;
                let mut extra_member = false;
                for (name, member) in payload.iter() {
                    match name {
                        "type" => match member.as_str() {
                            Some(text) => type_identity = Some(text.to_owned()),
                            None => invalid_type = true,
                        },
                        "components" => match member.as_array() {
                            Some(items) => components = Some(items.collect::<Vec<_>>()),
                            None => invalid_components = true,
                        },
                        _ => extra_member = true,
                    }
                }
                match components {
                    Some(items) if !items.is_empty() => {
                        open.push(Open::Tuple {
                            type_identity,
                            extra_member,
                            invalid_components,
                            invalid_type,
                            remaining: items.len(),
                            items: Vec::with_capacity(items.len()),
                        });
                        pending.extend(items.into_iter().rev());
                    }
                    components => {
                        finished = Some(push(
                            &mut nodes,
                            RawNode::Tuple {
                                type_identity,
                                components: components.map(|_| Vec::new()),
                                extra_member,
                                invalid_components,
                                invalid_type,
                            },
                        ));
                    }
                }
            }
            "variant" => {
                // FR-360 item 9: the payload is an object; its members are
                // kept as read so admission judges a missing or extra one
                // in its own order. A member that is not text is not this
                // shape.
                let Some(payload) = payload.as_object() else {
                    return Ok(None);
                };
                let mut type_identity = None;
                let mut case = None;
                let mut extra_member = false;
                let mut components = None;
                let mut invalid_components = false;
                let mut invalid_type = false;
                let mut invalid_case = false;
                for (name, member) in payload.iter() {
                    match name {
                        "type" => match member.as_str() {
                            Some(text) => type_identity = Some(text.to_owned()),
                            None => invalid_type = true,
                        },
                        "case" => match member.as_str() {
                            Some(text) => case = Some(text.to_owned()),
                            None => invalid_case = true,
                        },
                        "components" => match member.as_array() {
                            Some(items) => components = Some(items.collect::<Vec<_>>()),
                            None => invalid_components = true,
                        },
                        _ => extra_member = true,
                    }
                }
                match components {
                    Some(items) if !items.is_empty() => {
                        open.push(Open::Variant {
                            type_identity,
                            case,
                            extra_member,
                            invalid_components,
                            invalid_type,
                            invalid_case,
                            remaining: items.len(),
                            items: Vec::with_capacity(items.len()),
                        });
                        pending.extend(items.into_iter().rev());
                    }
                    components => {
                        finished = Some(push(
                            &mut nodes,
                            RawNode::Variant {
                                type_identity,
                                case,
                                extra_member,
                                components: components.map(|_| Vec::new()),
                                invalid_components,
                                invalid_type,
                                invalid_case,
                            },
                        ));
                    }
                }
            }
            _ => {
                finished = Some(push(
                    &mut nodes,
                    RawNode::ObjectMembers(object.keys().map(str::to_owned).collect()),
                ));
            }
        }
    }
}

/// A native payload object as read: its `kind`, every other member's text in
/// document order, and, at the top level, each member that is itself a
/// payload object (a Quantity's `magnitude`, a Rational or a Decimal object)
/// read one level down.
#[ix_trace_rs::string_edge]
fn native_object(object: Object<'_>, nested: bool) -> NativeObject {
    let kind = match object.member("kind").map(|kind| kind.as_str()) {
        None | Some(None) => RawNativeKind::NotText,
        Some(Some("string")) => RawNativeKind::Known(NativeKind::String),
        Some(Some("uuid")) => RawNativeKind::Known(NativeKind::Uuid),
        Some(Some("timestamp")) => RawNativeKind::Known(NativeKind::Timestamp),
        Some(Some("bytes")) => RawNativeKind::Known(NativeKind::Bytes),
        Some(Some("json_object")) => RawNativeKind::Known(NativeKind::JsonObject),
        Some(Some("text")) => RawNativeKind::Known(NativeKind::Text),
        Some(Some("quantity")) => RawNativeKind::Known(NativeKind::Quantity),
        Some(Some("rational")) => RawNativeKind::Known(NativeKind::Rational),
        Some(Some("decimal")) => RawNativeKind::Known(NativeKind::Decimal),
        Some(Some("float32")) => RawNativeKind::Known(NativeKind::Float32),
        Some(Some("float64")) => RawNativeKind::Known(NativeKind::Float64),
        Some(Some(_)) => RawNativeKind::Unknown,
    };
    let members = object
        .iter()
        .filter(|(name, _)| *name != "kind")
        .map(|(name, value)| (name.to_owned(), value.as_str().map(str::to_owned)))
        .collect();
    let objects = if nested {
        Vec::new()
    } else {
        object
            .iter()
            .filter(|(name, _)| *name != "kind")
            .filter_map(|(name, value)| {
                let inner = value.as_object()?;
                inner.member("kind")?;
                Some((name.to_owned(), native_object(inner, true)))
            })
            .collect()
    };
    let kind_at = object
        .iter()
        .position(|(name, _)| name == "kind")
        .unwrap_or(0);
    NativeObject {
        kind,
        members,
        kind_at,
        objects,
    }
}
