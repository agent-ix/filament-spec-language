// SPDX-License-Identifier: AGPL-3.0-or-later
//! Write the snapshot value arena through the canonical event writer.

use filament_canonical::{Encode, Error, Limits, Sink, WorkKind, Writer};
use filament_exact::CollectionKind;
use ix_trace_rs::implements;

use super::write::{self, Encoded, Funding};
use super::{
    collection_tag, AdmissionFailure, NativeKind, NativeObject, RawNativeKind, RawNode,
    SnapshotValue,
};

/// Ordering keys for unordered groups. Only their child indexes stay live
/// after each group, so the canonical key allocations are promptly released.
type Orders = Vec<(usize, Vec<usize>)>;

pub(super) struct FieldWire<'a> {
    pub(super) value: &'a SnapshotValue,
    pub(super) funding: Option<Funding<'a>>,
}

impl Encode for FieldWire<'_> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        self.write(writer).map_err(|failure| failure.into_error())
    }
}

pub(super) enum FieldFailure {
    Canonical(Error),
    Admission(AdmissionFailure),
}

impl FieldFailure {
    fn into_error(self) -> Error {
        match self {
            Self::Canonical(error) => error,
            Self::Admission(_) => invariant(),
        }
    }
}

impl From<Error> for FieldFailure {
    fn from(error: Error) -> Self {
        Self::Canonical(error)
    }
}

impl From<AdmissionFailure> for FieldFailure {
    fn from(failure: AdmissionFailure) -> Self {
        Self::Admission(failure)
    }
}

impl FieldWire<'_> {
    #[implements("FR-106-AC-53", "FR-106-AC-55", "FR-106-AC-57", "FSpec-FR-840-AC-6")]
    pub(super) fn write<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), FieldFailure> {
        let mut orders = Orders::new();
        for (index, node) in self.value.nodes.iter().enumerate() {
            writer.admit_work(WorkKind::DocumentVisit, 1)?;
            let RawNode::Collection { kind, items } = node else {
                continue;
            };
            if !matches!(kind, CollectionKind::Set | CollectionKind::Bag) || items.len() < 2 {
                continue;
            }

            let mut keys = Vec::new();
            writer.reserve_list(&mut keys, items.len())?;
            for item in items {
                let encoding = NodeWire {
                    value: self.value,
                    root: *item,
                    orders: &orders,
                };
                let key = match self.funding {
                    Some(funding) => write::encode_funded(&encoding, funding)?,
                    None => Encoded::unfunded(filament_canonical::to_vec(
                        &encoding,
                        Limits::new(u64::MAX),
                    )?),
                };
                keys.push((key, *item));
            }
            writer.admit_work(WorkKind::WriterSort, keys.len())?;
            keys.sort_unstable_by(|(left, _), (right, _)| left.bytes().cmp(right.bytes()));
            let mut sorted = Vec::new();
            writer.reserve_list(&mut sorted, keys.len())?;
            sorted.extend(keys.into_iter().map(|(_, item)| item));
            writer.reserve_list(&mut orders, 1)?;
            orders.push((index, sorted));
        }

        NodeWire {
            value: self.value,
            root: self.value.root,
            orders: &orders,
        }
        .encode_into(writer)?;
        Ok(())
    }
}

struct NodeWire<'a> {
    value: &'a SnapshotValue,
    root: usize,
    orders: &'a Orders,
}

enum Task<'a> {
    Node(usize),
    Items(&'a [usize]),
    Fields(&'a [(String, usize)]),
    Native(&'a NativeObject),
    NativeMembers(&'a NativeObject, &'a [(String, Option<String>)]),
    ObjectEnd,
    ArrayEnd,
}

impl<'a> NodeWire<'a> {
    fn children(&self, node: usize, supplied: &'a [usize]) -> &'a [usize] {
        let Ok(index) = self.orders.binary_search_by_key(&node, |(index, _)| *index) else {
            return supplied;
        };
        &self.orders[index].1
    }
}

impl Encode for NodeWire<'_> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        let mut tasks = Vec::new();
        writer.reserve_list(&mut tasks, 1)?;
        tasks.push(Task::Node(self.root));
        while let Some(task) = tasks.pop() {
            writer.admit_work(WorkKind::DocumentVisit, 1)?;
            match task {
                Task::Node(index) => {
                    let node = self.value.nodes.get(index).ok_or_else(invariant)?;
                    writer.reserve_list(&mut tasks, 3)?;
                    match node {
                        RawNode::NonObject | RawNode::ObjectMembers(_) => return Err(invariant()),
                        RawNode::Native(native) => tasks.push(Task::Native(native)),
                        RawNode::Boolean(held) => {
                            member(writer, "boolean")?;
                            writer.bool(*held)?;
                            writer.end_object()?;
                        }
                        RawNode::Integer(text) => {
                            member(writer, "integer")?;
                            writer.string(text)?;
                            writer.end_object()?;
                        }
                        RawNode::Absent => {
                            member_object(writer, "absent")?;
                            writer.end_object()?;
                            writer.end_object()?;
                        }
                        RawNode::Present(child) => {
                            member(writer, "present")?;
                            tasks.push(Task::ObjectEnd);
                            tasks.push(Task::Node(*child));
                        }
                        RawNode::Reference(reference) => {
                            member_object(writer, "reference")?;
                            string(writer, "population", reference.population.as_str())?;
                            string(writer, "key", &reference.key)?;
                            writer.end_object()?;
                            writer.end_object()?;
                        }
                        RawNode::Collection { kind, items } => {
                            member(writer, collection_tag(*kind))?;
                            writer.begin_array()?;
                            tasks.extend([
                                Task::ObjectEnd,
                                Task::ArrayEnd,
                                Task::Items(self.children(index, items)),
                            ]);
                        }
                        RawNode::Tuple {
                            type_identity,
                            components,
                            ..
                        }
                        | RawNode::Variant {
                            type_identity,
                            components,
                            ..
                        } => {
                            let (name, case) = match node {
                                RawNode::Variant { case, .. } => ("variant", case.as_deref()),
                                _ => ("tuple", None),
                            };
                            member_object(writer, name)?;
                            if let Some(ty) = type_identity {
                                string(writer, "type", ty)?;
                            }
                            if let Some(case) = case {
                                string(writer, "case", case)?;
                            }
                            if let Some(components) = components {
                                writer.name("components")?;
                                writer.begin_array()?;
                                writer.reserve_list(&mut tasks, 4)?;
                                tasks.extend([
                                    Task::ObjectEnd,
                                    Task::ObjectEnd,
                                    Task::ArrayEnd,
                                    Task::Items(components),
                                ]);
                            } else {
                                writer.end_object()?;
                                writer.end_object()?;
                            }
                        }
                        RawNode::Record {
                            type_identity,
                            fields,
                            ..
                        } => {
                            member_object(writer, "record")?;
                            string(writer, "type", type_identity)?;
                            writer.name("fields")?;
                            writer.begin_object()?;
                            writer.reserve_list(&mut tasks, 4)?;
                            tasks.extend([
                                Task::ObjectEnd,
                                Task::ObjectEnd,
                                Task::ObjectEnd,
                                Task::Fields(fields),
                            ]);
                        }
                    }
                }
                Task::Items(items) => {
                    if let Some((first, rest)) = items.split_first() {
                        writer.reserve_list(&mut tasks, 2)?;
                        tasks.extend([Task::Items(rest), Task::Node(*first)]);
                    }
                }
                Task::Fields(fields) => {
                    if let Some(((name, first), rest)) = fields.split_first() {
                        writer.name(name)?;
                        writer.reserve_list(&mut tasks, 2)?;
                        tasks.extend([Task::Fields(rest), Task::Node(*first)]);
                    }
                }
                Task::Native(native) => {
                    writer.begin_object()?;
                    writer.name("kind")?;
                    match native.kind {
                        RawNativeKind::Known(kind) => writer.string(kind_name(kind))?,
                        RawNativeKind::Unknown | RawNativeKind::NotText => writer.null()?,
                    }
                    writer.reserve_list(&mut tasks, 2)?;
                    tasks.extend([
                        Task::ObjectEnd,
                        Task::NativeMembers(native, &native.members),
                    ]);
                }
                Task::NativeMembers(native, members) => {
                    if let Some(((name, text), rest)) = members.split_first() {
                        writer.name(name)?;
                        writer.reserve_list(&mut tasks, 2)?;
                        tasks.push(Task::NativeMembers(native, rest));
                        if let Some((_, object)) =
                            native.objects.iter().find(|(key, _)| key == name)
                        {
                            tasks.push(Task::Native(object));
                        } else if let Some(text) = text {
                            writer.string(text)?;
                        } else {
                            writer.null()?;
                        }
                    }
                }
                Task::ObjectEnd => writer.end_object()?,
                Task::ArrayEnd => writer.end_array()?,
            }
        }
        Ok(())
    }
}

fn string<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    name: &str,
    text: &str,
) -> Result<(), Error> {
    writer.name(name)?;
    writer.string(text)
}

fn member<S: Sink + ?Sized>(writer: &mut Writer<'_, S>, name: &str) -> Result<(), Error> {
    writer.begin_object()?;
    writer.name(name)
}

fn member_object<S: Sink + ?Sized>(writer: &mut Writer<'_, S>, name: &str) -> Result<(), Error> {
    member(writer, name)?;
    writer.begin_object()
}

fn invariant() -> Error {
    Error::Internal {
        invariant: "snapshot value has a canonical form",
    }
}

fn kind_name(kind: NativeKind) -> &'static str {
    match kind {
        NativeKind::String => "string",
        NativeKind::Uuid => "uuid",
        NativeKind::Timestamp => "timestamp",
        NativeKind::Bytes => "bytes",
        NativeKind::JsonObject => "json_object",
        NativeKind::Text => "text",
        NativeKind::Quantity => "quantity",
        NativeKind::Rational => "rational",
        NativeKind::Decimal => "decimal",
        NativeKind::Float32 => "float32",
        NativeKind::Float64 => "float64",
    }
}
