// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120 "State, state key and anchor" and "Applications and transition
//! identities": the shared FR-181 typed canonical encoding tree.
//!
//! A value, key or identity is built as an owned [`Enc`] tree and written
//! through `filament-canonical`'s event writer, or by [`Canonicalizer`] straight
//! to the same RFC 8785 bytes. The tree's depth follows the nesting of the
//! declared value types, so a recursive record makes it as deep as the value
//! it holds: building, writing and dropping it use heap work lists, and
//! [`Canonicalizer`] writes with a work list as well; comparing and cloning
//! use heap work lists too.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;
use std::sync::{Arc, RwLock};

use filament_canonical::{Encode, Error, InitializedKind, Limits, Sink, WorkKind, Writer};
use filament_exact::{EffectiveId, NodeKey, PathSegmentView};
use serde_json::Value as Json;

use filament_checked::key::DeclarationKey;
use ix_trace_rs::implements;

/// One JSON value in FR-181's typed canonical form, before it is written.
pub enum Enc {
    /// JSON null.
    Null,
    /// A boolean value.
    Bool(bool),
    /// A string value.
    Str(String),
    /// An ordered array of values.
    Array(Vec<Enc>),
    /// A structural node identity, written as its `{package, path, ordinal}`
    /// object.
    Node(NodeKey),
    /// A structural effective declaration identity, written as FR-201's
    /// recursive `{owner_effective_type, original}` record.
    Effective(EffectiveId),
    /// Members in any order: the writer sorts them (RFC 8785 section 3.2.3).
    Object(Vec<(&'static str, Enc)>),
    /// A value many members and keys share, with its RFC 8785 bytes found
    /// once when it was made ([`Enc::shared`]): written as the value it
    /// holds, and by [`Canonicalizer`] as those bytes.
    Shared(Arc<SharedEnc>),
    /// A checked declaration identity as a string.
    Declaration(DeclarationKey),
    /// A canonical JSON value carried by an admitted transition identity.
    Json(Json),
    /// FR-181's `map`, `{"type":"map","entries":[{"key":..,"value":..}, ...]}`,
    /// its entries in any order: they are written ascending by the key's
    /// RFC 8785 bytes, entries with equal key bytes in the order held.
    Map(Vec<(Enc, Enc)>),
    /// A value FR-181's typed canonical form does not yet cover here; it has
    /// no encoding, and writing it refuses with this description.
    Unencodable(&'static str),
}

/// One step of the iterative writer of an [`Enc`] tree: a value still to
/// write, or the event that follows the values pushed above it.
enum Step<'a> {
    Value(&'a Enc),
    BeginArray,
    EndArray,
    BeginObject,
    EndObject,
    Name(&'a str),
    Text(&'static str),
}

// The original walker is shared; strict callers reject a missing lower
// capability before entering its unadmitted diagnostic/number operations.
/// How unsupported encoding values are reported to the caller.
pub enum EncodeAdmission<'a> {
    /// Legacy callers receive the default refusal.
    Legacy,
    /// Funded callers provide the existing diagnostic callback.
    Funded(&'a mut dyn FnMut(&'static str) -> Error),
}
impl EncodeAdmission<'_> {
    /// Refuse an unsupported value through this admission's error route.
    pub fn unsupported(&mut self, reason: &'static str) -> Error {
        match self {
            Self::Legacy => unencodable(reason),
            Self::Funded(reject) => reject(reason),
        }
    }
}
impl Encode for Enc {
    #[implements("FR-120-AC-42")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        self.encode_admitted(writer, &mut EncodeAdmission::Legacy)
    }
}
impl Enc {
    /// Writes the tree with an explicit step stack, so the depth of a
    /// recursive record (FR-262 Behavior 1, 3 and 4) costs heap and never
    /// thread stack. A map's keys are encoded to order the entries, by
    /// [`Canonicalizer`]'s work list: a map nested through a map key costs
    /// no native frame either, and a map of one entry or none needs no key
    /// bytes at all.
    #[implements("FR-120-AC-42")]
    pub fn encode_admitted<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
        admission: &mut EncodeAdmission<'_>,
    ) -> Result<(), Error> {
        let limits = Limits::new(u64::MAX);
        let canonical = Canonicalizer::default();
        let mut orders = Orders::new();
        let mut steps = Vec::new();
        writer.reserve_list(&mut steps, 1)?;
        writer.admit_initialized(InitializedKind::EncodeTask, size_of::<Step<'_>>())?;
        steps.push(Step::Value(self));
        while let Some(step) = steps.pop() {
            writer.admit_work(WorkKind::DocumentVisit, 1)?;
            let value = match step {
                Step::Value(value) => value,
                Step::BeginArray => {
                    writer.begin_array()?;
                    continue;
                }
                Step::EndArray => {
                    writer.end_array()?;
                    continue;
                }
                Step::BeginObject => {
                    writer.begin_object()?;
                    continue;
                }
                Step::EndObject => {
                    writer.end_object()?;
                    continue;
                }
                Step::Name(name) => {
                    writer.name(name)?;
                    continue;
                }
                Step::Text(text) => {
                    writer.string(text)?;
                    continue;
                }
            };
            // The events of one value, in writing order; pushed reversed.
            let mut events: Vec<Step<'_>> = Vec::new();
            match value {
                Self::Null => writer.null()?,
                Self::Bool(value) => writer.bool(*value)?,
                Self::Str(value) => writer.string(value)?,
                Self::Json(value) => match admission {
                    EncodeAdmission::Legacy => value.encode_into(writer)?,
                    EncodeAdmission::Funded(reject) => {
                        return Err(reject("JSON AST numeric codec has no funded admission"))
                    }
                },
                Self::Array(items) => {
                    let count = items.len().checked_add(2).ok_or(Error::Allocation {
                        requested: usize::MAX,
                    })?;
                    writer.reserve_list(&mut events, count)?;
                    writer.admit_initialized(
                        InitializedKind::EncodeTask,
                        count
                            .checked_mul(size_of::<Step<'_>>())
                            .ok_or(Error::Allocation {
                                requested: usize::MAX,
                            })?,
                    )?;
                    events.push(Step::BeginArray);
                    events.extend(items.iter().map(Step::Value));
                    events.push(Step::EndArray);
                }
                Self::Node(key) => BorrowedIdentity::Node(key).encode_into(writer)?,
                Self::Effective(id) => BorrowedIdentity::Effective(id).encode_into(writer)?,
                Self::Shared(shared) => {
                    writer.reserve_list(&mut events, 1)?;
                    writer.admit_initialized(InitializedKind::EncodeTask, size_of::<Step<'_>>())?;
                    events.push(Step::Value(&shared.value));
                }
                Self::Declaration(key) => BorrowedIdentity::Declaration(key).encode_into(writer)?,
                Self::Object(members) => {
                    let count = members
                        .len()
                        .checked_mul(2)
                        .and_then(|count| count.checked_add(2))
                        .ok_or(Error::Allocation {
                            requested: usize::MAX,
                        })?;
                    writer.reserve_list(&mut events, count)?;
                    writer.admit_initialized(
                        InitializedKind::EncodeTask,
                        count
                            .checked_mul(size_of::<Step<'_>>())
                            .ok_or(Error::Allocation {
                                requested: usize::MAX,
                            })?,
                    )?;
                    events.push(Step::BeginObject);
                    for (name, value) in members {
                        events.push(Step::Name(name));
                        events.push(Step::Value(value));
                    }
                    events.push(Step::EndObject);
                }
                Self::Map(entries) => {
                    // A key with no encoding sorts first, so writing it
                    // refuses before any other entry is written.
                    let order =
                        map_order(entries, &mut orders, &canonical, limits, writer, admission)?;
                    let count = entries
                        .len()
                        .checked_mul(6)
                        .and_then(|count| count.checked_add(7))
                        .ok_or(Error::Allocation {
                            requested: usize::MAX,
                        })?;
                    writer.reserve_list(&mut events, count)?;
                    writer.admit_initialized(
                        InitializedKind::EncodeTask,
                        count
                            .checked_mul(size_of::<Step<'_>>())
                            .ok_or(Error::Allocation {
                                requested: usize::MAX,
                            })?,
                    )?;
                    events.push(Step::BeginObject);
                    events.push(Step::Name("entries"));
                    events.push(Step::BeginArray);
                    for (key, value) in order.iter().filter_map(|index| entries.get(*index)) {
                        events.push(Step::BeginObject);
                        events.push(Step::Name("key"));
                        events.push(Step::Value(key));
                        events.push(Step::Name("value"));
                        events.push(Step::Value(value));
                        events.push(Step::EndObject);
                    }
                    events.push(Step::EndArray);
                    events.push(Step::Name("type"));
                    events.push(Step::Text("map"));
                    events.push(Step::EndObject);
                }
                Self::Unencodable(what) => return Err(admission.unsupported(what)),
            }
            writer.reserve_list(&mut steps, events.len())?;
            writer.admit_initialized(
                InitializedKind::EncodeTask,
                events
                    .len()
                    .checked_mul(size_of::<Step<'_>>())
                    .ok_or(Error::Allocation {
                        requested: usize::MAX,
                    })?,
            )?;
            steps.extend(events.into_iter().rev());
        }
        Ok(())
    }
}

/// The identity leaves shared by the retained tree and its canonical cache.
enum BorrowedIdentity<'a> {
    Node(&'a NodeKey),
    Effective(&'a EffectiveId),
    Declaration(&'a DeclarationKey),
}

impl Encode for BorrowedIdentity<'_> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        match self {
            Self::Node(key) => {
                fsl_foundation::node_wire::project_node_key(key, &mut AdmittedNode(writer))
            }
            Self::Effective(id) => write_effective(writer, id),
            Self::Declaration(key) => {
                let mut scratch = Scratch::admitted(writer);
                let bytes = scratch.bytes(&DeclarationRecord::of_key(key), Limits::new(u64::MAX));
                let refusal = scratch.refusal.take();
                drop(scratch);
                if let Some(error) = refusal {
                    return Err(error);
                }
                let bytes = bytes.ok_or_else(|| unencodable(UNENCODABLE_DECLARATION))?;
                writer.admit_work(WorkKind::DocumentVisit, bytes.len())?;
                let text =
                    String::from_utf8(bytes).map_err(|_| unencodable(UNENCODABLE_DECLARATION))?;
                writer.string(&text)
            }
        }
    }
}

/// Encode a supplied structural node identity through the canonical writer.
#[implements("FR-120-AC-42")]
pub fn encode_node_identity<S: Sink + ?Sized>(
    key: &NodeKey,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    BorrowedIdentity::Node(key).encode_into(writer)
}

struct AdmittedNode<'w, 's, S: Sink + ?Sized>(&'w mut Writer<'s, S>);

impl<S: Sink + ?Sized> fsl_foundation::node_wire::NodeIdentitySink for AdmittedNode<'_, '_, S> {
    type Error = Error;
    fn visit(&mut self) -> Result<(), Error> {
        self.0.admit_work(WorkKind::DocumentVisit, 1)
    }
    fn begin_object(&mut self) -> Result<(), Error> {
        self.0.begin_object()
    }
    fn name(&mut self, name: &'static str) -> Result<(), Error> {
        self.0.name(name)
    }
    fn ordinal(&mut self, ordinal: u64) -> Result<(), Error> {
        self.0.integer(i128::from(ordinal))
    }
    fn text(&mut self, text: &str) -> Result<(), Error> {
        self.0.string(text)
    }
    fn begin_array(&mut self) -> Result<(), Error> {
        self.0.begin_array()
    }
    fn end_array(&mut self) -> Result<(), Error> {
        self.0.end_array()
    }
    fn end_object(&mut self) -> Result<(), Error> {
        self.0.end_object()
    }
    fn push_path<'a>(
        &mut self,
        stack: &mut Vec<filament_exact::NodePathIter<'a>>,
        path: filament_exact::NodePathIter<'a>,
    ) -> Result<(), Error> {
        self.0.reserve_list(stack, 1)?;
        self.0.admit_initialized(
            InitializedKind::EncodeTask,
            size_of::<filament_exact::NodePathIter<'a>>(),
        )?;
        stack.push(path);
        Ok(())
    }
}

/// The declaration identity fields used by the canonical encoding tree.
#[derive(Clone, Copy)]
pub struct DeclarationRecord<'a> {
    /// The owning package identity.
    pub package: &'a str,
    /// The declaration node identity.
    pub node: &'a str,
}

impl<'a> DeclarationRecord<'a> {
    /// Project a checked declaration key into its wire identity fields.
    pub fn of_key(key: &'a DeclarationKey) -> Self {
        Self {
            package: &key.package,
            node: &key.node,
        }
    }

    /// Project a node identity's final text path segment, if present.
    pub fn of_node(key: &'a NodeKey) -> Option<Self> {
        match Self::of_node_with_work(key, &mut || Ok::<_, core::convert::Infallible>(())) {
            Ok(record) => record,
            Err(never) => match never {},
        }
    }

    /// Project a node identity while admitting each path segment visited.
    pub fn of_node_with_work<E>(
        key: &'a NodeKey,
        work: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Option<Self>, E> {
        let view = key.view();
        let mut path = view.path();
        let mut last = None;
        loop {
            work()?;
            match path.next() {
                Some(segment) => last = Some(segment),
                None => break,
            }
        }
        Ok(match last {
            Some(PathSegmentView::Text(node)) => Some(Self {
                package: view.package(),
                node,
            }),
            Some(PathSegmentView::Node(_)) | None => None,
        })
    }

    /// Write the declaration record as bounded canonical JSON text.
    pub fn text(self, limits: Limits) -> Result<String, Error> {
        let bytes = filament_canonical::to_vec(&self, limits)?;
        String::from_utf8(bytes).map_err(|_| Error::Serialize("canonical text is UTF-8".into()))
    }
}

impl Encode for DeclarationRecord<'_> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("node")?;
        writer.string(self.node)?;
        writer.name("package")?;
        writer.string(self.package)?;
        writer.end_object()
    }
}

fn write_effective<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    id: &EffectiveId,
) -> Result<(), Error> {
    let chain = id.owner_chain();
    for original in chain.iter().rev() {
        writer.begin_object()?;
        writer.name("original")?;
        writer.begin_object()?;
        writer.name("node")?;
        writer.string(original.node())?;
        writer.name("package")?;
        writer.string(original.package())?;
        writer.end_object()?;
        writer.name("owner_effective_type")?;
    }
    // Structural encoders need a null event for the root owner.
    writer.null()?;
    for _ in chain {
        writer.end_object()?;
    }
    Ok(())
}

impl Drop for Enc {
    /// Dismantles a deep tree with a work list: the derived drop recurses
    /// once per nesting level and overflows the stack on a recursive record.
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        filament_walk::drop_children(self, take_children);
    }
}

/// Move an encoding tree's directly owned children to `pending` iteratively.
pub fn take_children(value: &mut Enc, pending: &mut Vec<Enc>) {
    match value {
        Enc::Array(items) => pending.extend(std::mem::take(items)),
        Enc::Object(members) => {
            pending.extend(std::mem::take(members).into_iter().map(|(_, value)| value));
        }
        Enc::Map(entries) => {
            for (key, value) in std::mem::take(entries) {
                pending.push(key);
                pending.push(value);
            }
        }
        Enc::Shared(shared) => {
            // A shared value another handle keeps is dismantled by its last
            // handle.
            if let Some(shared) = Arc::get_mut(shared) {
                pending.push(std::mem::replace(&mut shared.value, Enc::Null));
            }
        }
        Enc::Json(value) => match value {
            Json::Array(items) => {
                pending.extend(std::mem::take(items).into_iter().map(Enc::Json));
            }
            Json::Object(members) => {
                pending.extend(std::mem::take(members).into_values().map(Enc::Json));
            }
            Json::Null | Json::Bool(_) | Json::Number(_) | Json::String(_) => {}
        },
        Enc::Null
        | Enc::Bool(_)
        | Enc::Str(_)
        | Enc::Node(_)
        | Enc::Effective(_)
        | Enc::Declaration(_)
        | Enc::Unencodable(_) => {}
    }
}

/// One step of the iterative clone of an [`Enc`] tree.
enum CloneStep<'a> {
    /// Clone this value: a leaf at once, any other after its children.
    Enter(&'a Enc),
    /// Every child of this value was cloned: build it from them.
    Build(&'a Enc),
}

enum TreeParts<'a> {
    Null,
    Bool(&'a bool),
    Str(&'a String),
    Array(&'a [Enc]),
    Node(&'a NodeKey),
    Effective(&'a EffectiveId),
    Object(&'a [(&'static str, Enc)]),
    Shared(&'a Arc<SharedEnc>),
    Declaration(&'a DeclarationKey),
    Json(&'a Json),
    Map(&'a [(Enc, Enc)]),
    Unencodable(&'static str),
}

impl Enc {
    fn tree_parts(&self) -> TreeParts<'_> {
        match self {
            Self::Null => TreeParts::Null,
            Self::Bool(value) => TreeParts::Bool(value),
            Self::Str(value) => TreeParts::Str(value),
            Self::Array(value) => TreeParts::Array(value),
            Self::Node(value) => TreeParts::Node(value),
            Self::Effective(value) => TreeParts::Effective(value),
            Self::Object(value) => TreeParts::Object(value),
            Self::Shared(value) => TreeParts::Shared(value),
            Self::Declaration(value) => TreeParts::Declaration(value),
            Self::Json(value) => TreeParts::Json(value),
            Self::Map(value) => TreeParts::Map(value),
            Self::Unencodable(value) => TreeParts::Unencodable(value),
        }
    }
}

impl Clone for Enc {
    /// Clones with a work list: a derived clone recurses once per nesting
    /// level and overflows the stack on a recursive record.
    fn clone(&self) -> Self {
        let mut steps = vec![CloneStep::Enter(self)];
        // The clones of finished children, in order, awaiting their parent.
        let mut built: Vec<Enc> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                CloneStep::Enter(value) => match value.tree_parts() {
                    TreeParts::Null => built.push(Self::Null),
                    TreeParts::Bool(flag) => built.push(Self::Bool(*flag)),
                    TreeParts::Str(text) => built.push(Self::Str(text.clone())),
                    TreeParts::Node(key) => built.push(Self::Node(key.clone())),
                    TreeParts::Effective(id) => built.push(Self::Effective(id.clone())),
                    TreeParts::Shared(shared) => built.push(Self::Shared(Arc::clone(shared))),
                    TreeParts::Declaration(key) => built.push(Self::Declaration(key.clone())),
                    TreeParts::Json(value) => built.push(Self::Json(value.clone())),
                    TreeParts::Unencodable(what) => built.push(Self::Unencodable(what)),
                    TreeParts::Array(items) => {
                        steps.push(CloneStep::Build(value));
                        steps.extend(items.iter().rev().map(CloneStep::Enter));
                    }
                    TreeParts::Object(members) => {
                        steps.push(CloneStep::Build(value));
                        steps.extend(members.iter().rev().map(|(_, item)| CloneStep::Enter(item)));
                    }
                    TreeParts::Map(entries) => {
                        steps.push(CloneStep::Build(value));
                        for (key, item) in entries.iter().rev() {
                            steps.push(CloneStep::Enter(item));
                            steps.push(CloneStep::Enter(key));
                        }
                    }
                },
                CloneStep::Build(value) => match value {
                    Self::Array(items) => {
                        let from = built.len().saturating_sub(items.len());
                        let children = built.split_off(from);
                        built.push(Self::Array(children));
                    }
                    Self::Object(members) => {
                        let from = built.len().saturating_sub(members.len());
                        let children = built.split_off(from);
                        built.push(Self::Object(
                            members
                                .iter()
                                .map(|(name, _)| *name)
                                .zip(children)
                                .collect(),
                        ));
                    }
                    Self::Map(entries) => {
                        let from = built.len().saturating_sub(entries.len().saturating_mul(2));
                        let mut children = built.split_off(from).into_iter();
                        let mut cloned = Vec::with_capacity(entries.len());
                        while let (Some(key), Some(item)) = (children.next(), children.next()) {
                            cloned.push((key, item));
                        }
                        built.push(Self::Map(cloned));
                    }
                    // Only a value with children is built.
                    Self::Null
                    | Self::Bool(_)
                    | Self::Str(_)
                    | Self::Node(_)
                    | Self::Effective(_)
                    | Self::Shared(_)
                    | Self::Declaration(_)
                    | Self::Json(_)
                    | Self::Unencodable(_) => {}
                },
            }
        }
        built.pop().expect("the root's build leaves its clone")
    }
}

/// One step of the iterative comparison of two [`Enc`] trees.
enum CompareStep<'a> {
    /// Compare these two values.
    Pair(&'a Enc, &'a Enc),
    /// An ordering already known; it decides when everything before it was
    /// equal.
    Settled(Ordering),
    /// Compare the bytes two shared values hold.
    Bytes(&'a Option<Arc<[u8]>>, &'a Option<Arc<[u8]>>),
}

/// Work admission used when comparing retained encoding trees.
pub trait EncCompareBudget {
    /// The caller's diagnostic or refusal type.
    type Error;

    /// Admit one work charge.
    fn work(&mut self, units: u64) -> Result<(), Self::Error>;
    /// Admit a size charge.
    fn size(&mut self, units: usize) -> Result<(), Self::Error>;
    /// Admit room for additional comparison work items.
    fn room<T>(&mut self, values: &mut Vec<T>, additional: usize) -> Result<(), Self::Error>;
    /// Compare bytes under the caller's accounting policy.
    fn bytes(&mut self, left: &[u8], right: &[u8]) -> Result<Ordering, Self::Error>;
    /// Compare node identities under the caller's accounting policy.
    fn nodes(&mut self, left: &NodeKey, right: &NodeKey) -> Result<Ordering, Self::Error>;
}

struct Unmetered;

impl EncCompareBudget for Unmetered {
    type Error = std::convert::Infallible;

    fn work(&mut self, _: u64) -> Result<(), Self::Error> {
        Ok(())
    }
    fn size(&mut self, _: usize) -> Result<(), Self::Error> {
        Ok(())
    }
    fn room<T>(&mut self, _: &mut Vec<T>, _: usize) -> Result<(), Self::Error> {
        Ok(())
    }
    fn bytes(&mut self, left: &[u8], right: &[u8]) -> Result<Ordering, Self::Error> {
        Ok(left.cmp(right))
    }
    fn nodes(&mut self, left: &NodeKey, right: &NodeKey) -> Result<Ordering, Self::Error> {
        Ok(left.cmp(right))
    }
}

impl Enc {
    /// The position of this value's variant, which orders values of
    /// different variants as the declaration order does.
    fn rank(&self) -> u8 {
        match self {
            Self::Null => 0,
            Self::Bool(_) => 1,
            Self::Str(_) => 2,
            Self::Array(_) => 3,
            Self::Node(_) => 4,
            Self::Effective(_) => 5,
            Self::Object(_) => 6,
            Self::Shared(_) => 7,
            Self::Declaration(_) => 8,
            Self::Json(_) => 9,
            Self::Map(_) => 10,
            Self::Unencodable(_) => 11,
        }
    }

    /// How two values of one variant compare, or `Equal` when that is up to
    /// the pairs and orderings pushed onto `steps` (in comparison order).
    fn compare_pair_selected<'a, B: EncCompareBudget>(
        &'a self,
        other: &'a Self,
        steps: &mut Vec<CompareStep<'a>>,
        budget: &mut B,
    ) -> Result<Ordering, B::Error> {
        budget.work(1)?;
        // The original steps in comparison order, pushed reversed.
        let mut ordered: Vec<CompareStep<'a>> = Vec::new();
        match (self, other) {
            (Self::Null, Self::Null) => return Ok(Ordering::Equal),
            (Self::Bool(left), Self::Bool(right)) => return Ok(left.cmp(right)),
            (Self::Str(left), Self::Str(right)) => {
                return budget.bytes(left.as_bytes(), right.as_bytes())
            }
            (Self::Node(left), Self::Node(right)) => return budget.nodes(left, right),
            (Self::Effective(left), Self::Effective(right)) => {
                if left.owner_chain().len() != right.owner_chain().len() {
                    return Ok(left.cmp(right));
                }
                for original in left.owner_chain().iter().chain(right.owner_chain()) {
                    budget.work(1)?;
                    budget.size(original.package().len())?;
                    budget.size(original.node().len())?;
                }
                return Ok(left.cmp(right));
            }
            (Self::Declaration(left), Self::Declaration(right)) => {
                let package = budget.bytes(left.package.as_bytes(), right.package.as_bytes())?;
                return if package.is_eq() {
                    budget.bytes(left.node.as_bytes(), right.node.as_bytes())
                } else {
                    Ok(package)
                };
            }
            (Self::Unencodable(left), Self::Unencodable(right)) => {
                return budget.bytes(left.as_bytes(), right.as_bytes())
            }
            (Self::Array(left), Self::Array(right)) => {
                budget.room(&mut ordered, left.len().min(right.len()))?;
                ordered.extend(left.iter().zip(right).map(|(l, r)| CompareStep::Pair(l, r)));
                budget.room(&mut ordered, 1)?;
                ordered.push(CompareStep::Settled(left.len().cmp(&right.len())));
            }
            (Self::Object(left), Self::Object(right)) => {
                for ((left_name, left), (right_name, right)) in left.iter().zip(right) {
                    let order = budget.bytes(left_name.as_bytes(), right_name.as_bytes())?;
                    budget.room(&mut ordered, 2)?;
                    ordered.push(CompareStep::Settled(order));
                    ordered.push(CompareStep::Pair(left, right));
                }
                budget.room(&mut ordered, 1)?;
                ordered.push(CompareStep::Settled(left.len().cmp(&right.len())));
            }
            (Self::Map(left), Self::Map(right)) => {
                for ((left_key, left), (right_key, right)) in left.iter().zip(right) {
                    budget.room(&mut ordered, 2)?;
                    ordered.push(CompareStep::Pair(left_key, right_key));
                    ordered.push(CompareStep::Pair(left, right));
                }
                budget.room(&mut ordered, 1)?;
                ordered.push(CompareStep::Settled(left.len().cmp(&right.len())));
            }
            (Self::Shared(left), Self::Shared(right)) => {
                budget.room(&mut ordered, 2)?;
                ordered.push(CompareStep::Pair(&left.value, &right.value));
                ordered.push(CompareStep::Bytes(&left.bytes, &right.bytes));
            }
            (left, right) => return Ok(left.rank().cmp(&right.rank())),
        }
        budget.room(steps, ordered.len())?;
        steps.extend(ordered.into_iter().rev());
        Ok(Ordering::Equal)
    }

    /// Compare two trees while charging each operation through `budget`.
    pub fn cmp_with_budget<B: EncCompareBudget>(
        &self,
        other: &Self,
        budget: &mut B,
    ) -> Result<Ordering, B::Error> {
        let mut steps = Vec::new();
        let first = self.compare_pair_selected(other, &mut steps, budget)?;
        if first.is_ne() {
            return Ok(first);
        }
        while let Some(step) = steps.pop() {
            budget.work(1)?;
            let ordering = match step {
                CompareStep::Pair(left, right) => {
                    left.compare_pair_selected(right, &mut steps, budget)?
                }
                CompareStep::Settled(ordering) => ordering,
                CompareStep::Bytes(left, right) => match (left, right) {
                    (Some(left), Some(right)) => budget.bytes(left, right)?,
                    _ => left.cmp(right),
                },
            };
            if ordering.is_ne() {
                return Ok(ordering);
            }
        }
        Ok(Ordering::Equal)
    }
}

impl Ord for Enc {
    /// Preserve the original variant/component order through the shared
    /// comparison recipe; ordinary callers have no diagnostic owner.
    fn cmp(&self, other: &Self) -> Ordering {
        match self.cmp_with_budget(other, &mut Unmetered) {
            Ok(order) => order,
            Err(never) => match never {},
        }
    }
}

impl PartialOrd for Enc {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for Enc {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for Enc {}

/// One step of the iterative `Debug` rendering of an [`Enc`] tree.
enum DebugStep<'a> {
    Value(&'a Enc),
    Text(&'static str),
    Name(&'a str),
    Bytes(&'a Option<Arc<[u8]>>),
}

impl fmt::Debug for Enc {
    /// Writes the shape a derived `Debug` gives on one line, with a work
    /// list: a derived `Debug` recurses once per nesting level and overflows
    /// the stack on a recursive record. The alternate (`{:#?}`) form is the
    /// same single line.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut steps = vec![DebugStep::Value(self)];
        while let Some(step) = steps.pop() {
            let value = match step {
                DebugStep::Value(value) => value,
                DebugStep::Text(text) => {
                    out.write_str(text)?;
                    continue;
                }
                DebugStep::Name(name) => {
                    write!(out, "{name:?}")?;
                    continue;
                }
                DebugStep::Bytes(bytes) => {
                    write!(out, "{bytes:?}")?;
                    continue;
                }
            };
            // The steps of one value in writing order; pushed reversed.
            let mut ordered: Vec<DebugStep<'_>> = Vec::new();
            match value {
                Self::Null => out.write_str("Null")?,
                Self::Bool(flag) => write!(out, "Bool({flag:?})")?,
                Self::Str(text) => write!(out, "Str({text:?})")?,
                Self::Node(key) => write!(
                    out,
                    "Node({})",
                    fsl_foundation::identity_text::node_for_message(key)
                )?,
                Self::Effective(id) => write!(
                    out,
                    "Effective({})",
                    fsl_foundation::identity_text::effective_text(id).unwrap_or_default()
                )?,
                Self::Declaration(key) => write!(out, "Declaration({key:?})")?,
                Self::Json(value) => write!(out, "Json({value})")?,
                Self::Unencodable(what) => write!(out, "Unencodable({what:?})")?,
                Self::Array(items) => {
                    ordered.push(DebugStep::Text("Array(["));
                    for (index, item) in items.iter().enumerate() {
                        if index > 0 {
                            ordered.push(DebugStep::Text(", "));
                        }
                        ordered.push(DebugStep::Value(item));
                    }
                    ordered.push(DebugStep::Text("])"));
                }
                Self::Object(members) => {
                    ordered.push(DebugStep::Text("Object(["));
                    for (index, (name, item)) in members.iter().enumerate() {
                        if index > 0 {
                            ordered.push(DebugStep::Text(", "));
                        }
                        ordered.push(DebugStep::Text("("));
                        ordered.push(DebugStep::Name(name));
                        ordered.push(DebugStep::Text(", "));
                        ordered.push(DebugStep::Value(item));
                        ordered.push(DebugStep::Text(")"));
                    }
                    ordered.push(DebugStep::Text("])"));
                }
                Self::Map(entries) => {
                    ordered.push(DebugStep::Text("Map(["));
                    for (index, (key, item)) in entries.iter().enumerate() {
                        if index > 0 {
                            ordered.push(DebugStep::Text(", "));
                        }
                        ordered.push(DebugStep::Text("("));
                        ordered.push(DebugStep::Value(key));
                        ordered.push(DebugStep::Text(", "));
                        ordered.push(DebugStep::Value(item));
                        ordered.push(DebugStep::Text(")"));
                    }
                    ordered.push(DebugStep::Text("])"));
                }
                Self::Shared(shared) => {
                    ordered.push(DebugStep::Text("Shared(SharedEnc { value: "));
                    ordered.push(DebugStep::Value(&shared.value));
                    ordered.push(DebugStep::Text(", bytes: "));
                    ordered.push(DebugStep::Bytes(&shared.bytes));
                    ordered.push(DebugStep::Text(" })"));
                }
            }
            steps.extend(ordered.into_iter().rev());
        }
        Ok(())
    }
}

/// What a declaration identity whose text does not encode is.
const UNENCODABLE_DECLARATION: &str = "a declaration identity";

/// The refusal of a value FR-181's typed canonical form does not cover.
fn unencodable(what: &str) -> Error {
    Error::Serialize(format!(
        "{what} has no typed canonical form in a model state"
    ))
}

/// The RFC 8785 bytes of [`Enc`] trees, written straight into one buffer.
///
/// A tree is written directly when it can be: the members of an object are
/// written in the order held and then arranged by name, a map's entries by
/// key bytes, and a string with nothing to escape is its UTF-8 bytes in
/// quotes (RFC 8785 section 3.2.2.2); any other string, and each node,
/// effective and declaration identity, is encoded by `filament-canonical`.
/// Those bytes are the ones `filament_canonical::to_vec` gives for the tree.
/// Whenever the tree has no encoding or its bytes exceed the caller's bound,
/// `filament_canonical::to_vec` writes it instead, so every refusal is
/// `filament-canonical`'s own. An identity's bytes are encoded once per
/// canonicalizer and reused, so the keys of one system encode each location
/// or reference they name once.
///
/// It is shared by the FSL model encoder and the source-free property kernels.
#[derive(Default)]
pub struct Canonicalizer {
    nodes: RwLock<HashMap<NodeKey, Arc<[u8]>>>,
    effective: RwLock<HashMap<EffectiveId, Arc<[u8]>>>,
    declarations: RwLock<HashMap<DeclarationKey, Arc<[u8]>>>,
}

/// The canonical bytes written so far, against the caller's byte bound.
///
/// Every write returns `None` when the direct path stops: the tree has no
/// encoding, or the bytes already exceed the bound, which the whole tree's
/// bytes then exceed too. `filament_canonical::to_vec` then decides.
struct Out {
    bytes: Vec<u8>,
    bound: u64,
}

impl Out {
    fn new(bound: u64) -> Self {
        Self {
            bytes: Vec::new(),
            bound,
        }
    }

    /// Append `bytes`, stopping past the bound.
    fn push<S: Sink + ?Sized>(
        &mut self,
        bytes: &[u8],
        scratch: &mut Scratch<'_, '_, S>,
    ) -> Option<()> {
        let length = u64::try_from(self.bytes.len().checked_add(bytes.len())?).ok()?;
        if length > self.bound {
            return None;
        }
        scratch.work(bytes.len())?;
        scratch.grow(&mut self.bytes, bytes.len())?;
        scratch.initialize::<u8>(bytes.len())?;
        self.bytes.extend_from_slice(bytes);
        Some(())
    }

    /// The bytes written, when `filament-canonical`'s writer gives them too:
    /// it buffers an object's bytes behind 32-bit offsets, so bytes past
    /// `u32::MAX` are left to it.
    fn finish(self) -> Option<Vec<u8>> {
        u32::try_from(self.bytes.len()).ok()?;
        Some(self.bytes)
    }
}

/// The order found for each map of two entries or more written while a key
/// was: the indices of its entries, ascending by their keys' bytes.
struct Orders {
    slots: Vec<Option<OrderEntry>>,
    len: usize,
}

struct OrderEntry {
    id: *const [(Enc, Enc)],
    order: Vec<usize>,
}

impl Orders {
    fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }

    fn slot<S: Sink + ?Sized>(
        slots: &[Option<OrderEntry>],
        id: *const [(Enc, Enc)],
        scratch: &mut Scratch<'_, '_, S>,
    ) -> Option<usize> {
        use std::hash::{Hash, Hasher};
        scratch.work(1)?;
        let mut hash = std::collections::hash_map::DefaultHasher::new();
        id.hash(&mut hash);
        let mut at = hash.finish() as usize & (slots.len() - 1);
        for _ in 0..slots.len() {
            scratch.work(1)?;
            match &slots[at] {
                None => return Some(at),
                Some(entry) if std::ptr::eq(entry.id, id) => return Some(at),
                Some(_) => at = (at + 1) & (slots.len() - 1),
            }
        }
        None
    }

    fn get<S: Sink + ?Sized>(
        &self,
        id: *const [(Enc, Enc)],
        scratch: &mut Scratch<'_, '_, S>,
    ) -> Option<&[usize]> {
        if self.slots.is_empty() {
            return None;
        }
        let at = Self::slot(&self.slots, id, scratch)?;
        self.slots[at].as_ref().map(|entry| entry.order.as_slice())
    }

    fn insert<S: Sink + ?Sized>(
        &mut self,
        id: *const [(Enc, Enc)],
        order: Vec<usize>,
        scratch: &mut Scratch<'_, '_, S>,
    ) -> Option<()> {
        // At most half full: ordinary lookup stays expected constant time,
        // while every collision and every rehash step is admitted separately.
        if self.len >= self.slots.len() / 2 {
            let count = self.slots.len().checked_mul(2)?.max(8);
            let mut slots = Vec::new();
            scratch.work(count)?;
            scratch.grow(&mut slots, count)?;
            scratch.initialize::<Option<OrderEntry>>(count)?;
            slots.resize_with(count, || None);
            for entry in &mut self.slots {
                scratch.work(1)?;
                if let Some(entry) = entry.take() {
                    let at = Self::slot(&slots, entry.id, scratch)?;
                    scratch.work(1)?;
                    slots[at] = Some(entry);
                }
            }
            self.slots = slots;
        }
        let at = Self::slot(&self.slots, id, scratch)?;
        scratch.work(1)?;
        if self.slots[at].is_none() {
            self.len += 1;
        }
        self.slots[at] = Some(OrderEntry { id, order });
        Some(())
    }
}

/// Working storage in the original tree walker is admitted through its
/// caller's canonical writer. The direct unreserved canonicalizer retains
/// its existing fallible-allocation fast path.
struct Scratch<'w, 's, S: Sink + ?Sized> {
    writer: Option<&'w mut Writer<'s, S>>,
    refusal: Option<Error>,
}

impl<'w, 's, S: Sink + ?Sized> Scratch<'w, 's, S> {
    fn unreserved() -> Self {
        Self {
            writer: None,
            refusal: None,
        }
    }

    fn admitted(writer: &'w mut Writer<'s, S>) -> Self {
        Self {
            writer: Some(writer),
            refusal: None,
        }
    }

    fn remember<T>(&mut self, result: Result<T, Error>) -> Option<T> {
        match result {
            Ok(value) => Some(value),
            Err(error) => {
                if self.refusal.is_none() {
                    self.refusal = Some(error);
                }
                None
            }
        }
    }

    fn work(&mut self, units: usize) -> Option<()> {
        if self.refusal.is_some() {
            return None;
        }
        let result = match self.writer.as_deref_mut() {
            Some(writer) => writer.admit_work(WorkKind::DocumentVisit, units),
            None => Ok(()),
        };
        self.remember(result)
    }

    fn grow<T>(&mut self, values: &mut Vec<T>, additional: usize) -> Option<()> {
        if self.refusal.is_some() {
            return None;
        }
        let result = match self.writer.as_deref_mut() {
            Some(writer) => writer.reserve_list(values, additional),
            None => values
                .try_reserve(additional)
                .map_err(|_| Error::Allocation {
                    requested: additional.saturating_mul(size_of::<T>()),
                }),
        };
        self.remember(result)
    }

    fn initialize<T>(&mut self, count: usize) -> Option<()> {
        let bytes = count.checked_mul(size_of::<T>());
        let result = match (self.writer.as_deref_mut(), bytes) {
            (_, None) => Err(Error::Allocation {
                requested: usize::MAX,
            }),
            (Some(writer), Some(bytes)) => {
                writer.admit_initialized(InitializedKind::EncodeTask, bytes)
            }
            (None, Some(_)) => Ok(()),
        };
        self.remember(result)
    }

    fn push<T>(&mut self, values: &mut Vec<T>, value: T) -> Option<()> {
        self.work(1)?;
        self.grow(values, 1)?;
        self.initialize::<T>(1)?;
        values.push(value);
        Some(())
    }

    fn extend<T>(
        &mut self,
        values: &mut Vec<T>,
        incoming: impl ExactSizeIterator<Item = T>,
    ) -> Option<()> {
        self.work(incoming.len())?;
        self.grow(values, incoming.len())?;
        self.initialize::<T>(incoming.len())?;
        values.extend(incoming);
        Some(())
    }

    fn sorted<T>(
        &mut self,
        values: &mut [T],
        comparison_work: impl Fn(&T, &T) -> usize,
        compare: impl Fn(&T, &T) -> Ordering,
    ) -> Option<()> {
        // Sort indices with the original position as a tie breaker, keeping
        // stable duplicate ordering without moving or cloning source values.
        // Heap sorting bounds comparisons by O(n log n), including on the
        // original unreserved route. Both working lists are admitted first.
        let mut indices = Vec::new();
        self.extend(&mut indices, 0..values.len())?;
        let compare_indices = |left: usize, right: usize| {
            compare(&values[left], &values[right]).then_with(|| left.cmp(&right))
        };
        let compare_work = |left: usize, right: usize| {
            comparison_work(&values[left], &values[right]).saturating_add(1)
        };
        for root in (0..indices.len() / 2).rev() {
            self.sift_indices(&mut indices, root, &compare_work, &compare_indices)?;
        }
        for end in (1..indices.len()).rev() {
            self.work(1)?;
            indices.swap(0, end);
            self.sift_indices(&mut indices[..end], 0, &compare_work, &compare_indices)?;
        }
        let mut destinations = Vec::new();
        self.extend(&mut destinations, 0..values.len())?;
        for (destination, source) in indices.into_iter().enumerate() {
            self.work(1)?;
            destinations[source] = destination;
        }
        for at in 0..values.len() {
            loop {
                self.work(1)?;
                let destination = destinations[at];
                if destination == at {
                    break;
                }
                self.work(2)?;
                values.swap(at, destination);
                destinations.swap(at, destination);
            }
        }
        Some(())
    }

    fn sift_indices(
        &mut self,
        indices: &mut [usize],
        mut root: usize,
        comparison_work: &impl Fn(usize, usize) -> usize,
        compare: &impl Fn(usize, usize) -> Ordering,
    ) -> Option<()> {
        while root < indices.len() / 2 {
            self.work(1)?;
            let mut child = root * 2 + 1;
            if child + 1 < indices.len() {
                self.work(comparison_work(indices[child], indices[child + 1]))?;
                if compare(indices[child], indices[child + 1]).is_lt() {
                    child += 1;
                }
            }
            self.work(comparison_work(indices[root], indices[child]))?;
            if !compare(indices[root], indices[child]).is_lt() {
                break;
            }
            self.work(1)?;
            indices.swap(root, child);
            root = child;
        }
        Some(())
    }

    fn bytes(&mut self, value: &impl Encode, limits: Limits) -> Option<Vec<u8>> {
        let Some(writer) = self.writer.as_deref_mut() else {
            return self.remember(filament_canonical::to_vec(value, limits));
        };
        let shared = RefCell::new(writer);
        let refusal = RefCell::new(None);
        let (result, bytes) = {
            let mut sink = ScratchBytes {
                bytes: Vec::new(),
                writer: &shared,
                refusal: &refusal,
            };
            let mut reservation = ScratchReservation {
                writer: &shared,
                refusal: &refusal,
            };
            let result = filament_canonical::encode_with_reservation(
                &mut sink,
                value,
                limits,
                &mut reservation,
            );
            let bytes = std::mem::take(&mut sink.bytes);
            drop(sink);
            (result, bytes)
        };
        if let Some(error) = refusal.into_inner() {
            return self.remember(Err(error));
        }
        self.remember(result.map(|_| bytes))
    }
}

/// Share the admitted stable ordering owner with borrowed protocol-key entries.
pub fn sort_admitted<T, S: Sink + ?Sized>(
    values: &mut [T],
    comparison_work: impl Fn(&T, &T) -> usize,
    compare: impl Fn(&T, &T) -> Ordering,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    let mut scratch = Scratch::admitted(writer);
    let result = scratch.sorted(values, comparison_work, compare);
    match scratch.refusal {
        Some(error) => Err(error),
        None => result.ok_or_else(|| unencodable("admitted ordering")),
    }
}

fn map_order<S: Sink + ?Sized>(
    entries: &[(Enc, Enc)],
    orders: &mut Orders,
    canonical: &Canonicalizer,
    limits: Limits,
    writer: &mut Writer<'_, S>,
    admission: &mut EncodeAdmission<'_>,
) -> Result<Vec<usize>, Error> {
    let mut scratch = Scratch::admitted(writer);
    let result = (|| {
        let mut order = Vec::new();
        if let Some(known) = orders.get(entries, &mut scratch) {
            scratch.extend(&mut order, known.iter().copied())?;
        } else if entries.len() > 1 {
            let mut keyed = Vec::new();
            for (index, (key, _)) in entries.iter().enumerate() {
                scratch.work(1)?;
                let bytes = canonical
                    .written_recording_with_scratch(key, limits, orders, &mut scratch)
                    .unwrap_or_default();
                scratch.push(&mut keyed, (bytes, index))?;
            }
            scratch.sorted(
                &mut keyed,
                |left, right| left.0.len().min(right.0.len()).saturating_add(1),
                |left, right| left.0.cmp(&right.0),
            )?;
            scratch.extend(&mut order, keyed.into_iter().map(|(_, index)| index))?;
        } else {
            scratch.extend(&mut order, 0..entries.len())?;
        }
        Some(order)
    })();
    match scratch.refusal {
        Some(error) => Err(error),
        None => result.ok_or_else(|| admission.unsupported("map ordering")),
    }
}

fn scratch_result(
    refusal: &RefCell<Option<Error>>,
    result: Result<(), Error>,
) -> Result<(), Error> {
    match result {
        Ok(()) => Ok(()),
        Err(error) => {
            let mut first = refusal.borrow_mut();
            if first.is_none() {
                *first = Some(error);
            }
            Err(Error::ReservationDenied { requested: 0 })
        }
    }
}

struct ScratchReservation<'a, 'w, 's, S: Sink + ?Sized> {
    writer: &'a RefCell<&'w mut Writer<'s, S>>,
    refusal: &'a RefCell<Option<Error>>,
}

impl<S: Sink + ?Sized> filament_canonical::Reservation for ScratchReservation<'_, '_, '_, S> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        scratch_result(self.refusal, self.writer.borrow_mut().reserve(bytes))
            .map_err(|_| filament_canonical::ReservationDenied)
    }

    fn request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), filament_canonical::ReservationDenied> {
        let result = match request {
            filament_canonical::ReservationRequest::Capacity { bytes } => {
                self.writer.borrow_mut().reserve(bytes)
            }
            filament_canonical::ReservationRequest::Work { kind, units } => {
                self.writer.borrow_mut().admit_work(kind, units)
            }
            filament_canonical::ReservationRequest::Initialized { kind, bytes } => {
                self.writer.borrow_mut().admit_initialized(kind, bytes)
            }
            _ => Err(Error::ReservationDenied { requested: 0 }),
        };
        scratch_result(self.refusal, result).map_err(|_| filament_canonical::ReservationDenied)
    }
}

struct ScratchBytes<'a, 'w, 's, S: Sink + ?Sized> {
    bytes: Vec<u8>,
    writer: &'a RefCell<&'w mut Writer<'s, S>>,
    refusal: &'a RefCell<Option<Error>>,
}

impl<S: Sink + ?Sized> Sink for ScratchBytes<'_, '_, '_, S> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let result = (|| {
            let mut writer = self.writer.borrow_mut();
            writer.admit_work(WorkKind::DocumentVisit, bytes.len())?;
            writer.reserve_list(&mut self.bytes, bytes.len())?;
            writer.admit_initialized(InitializedKind::WriterBuffer, bytes.len())?;
            self.bytes.extend_from_slice(bytes);
            Ok(())
        })();
        scratch_result(self.refusal, result)
    }
}

/// One step of [`Canonicalizer`]'s work list.
enum Task<'a> {
    /// Write this value.
    Value(&'a Enc),
    /// Write these bytes.
    Lit(&'static [u8]),
    /// Write these RFC 8785 bytes, written already.
    Bytes(&'a [u8]),
    /// Write these bytes, found while ordering a map's entries.
    Owned(Vec<u8>),
    /// Open an object's frame, after its `{`.
    ObjectStart,
    /// Write a member's name; `true` when a member went before it.
    Member(&'static str, bool),
    /// The member's value is written: note where it ended.
    MemberEnd(&'static str),
    /// Arrange the object's members by name and close it.
    ObjectEnd,
    /// Write the next map key into a buffer of its own.
    KeyBegin,
    /// The key is written: keep its bytes.
    KeyEnd,
    /// Every key of these entries is written: write the entries ascending
    /// by them.
    MapEnd(&'a [(Enc, Enc)]),
}

/// An object being written: where its members begin, where the member
/// being written began, and the span of each member written.
struct ObjectFrame {
    start: usize,
    from: usize,
    spans: Vec<(&'static str, usize, usize)>,
}

/// One `filament-canonical` string event's value.
struct Text<'t>(&'t str);

impl Encode for Text<'_> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.string(self.0)
    }
}

/// RFC 8785 section 3.2.3: member names compare by UTF-16 code units.
fn cmp_names(left: &str, right: &str) -> std::cmp::Ordering {
    left.encode_utf16().cmp(right.encode_utf16())
}

impl Canonicalizer {
    /// `value`'s RFC 8785 bytes under `limits`: the result
    /// `filament_canonical::to_vec(value, limits)` gives.
    ///
    /// # Errors
    ///
    /// The refusal `filament_canonical::to_vec(value, limits)` gives.
    #[implements("FR-120-AC-42")]
    pub fn to_vec(&self, value: &Enc, limits: Limits) -> Result<Vec<u8>, Error> {
        match self.written(value, limits) {
            Some(bytes) => Ok(bytes),
            None => filament_canonical::to_vec(value, limits),
        }
    }

    /// `value`'s RFC 8785 bytes under `limits`, when they can be written
    /// directly: the bytes `filament_canonical::to_vec(value, limits)` gives.
    ///
    /// `None` when `value` has no encoding or exceeds `limits`:
    /// `filament_canonical::to_vec` then decides the refusal.
    #[implements("FR-120-AC-42")]
    pub fn written(&self, value: &Enc, limits: Limits) -> Option<Vec<u8>> {
        let mut out = Out::new(limits.max_bytes());
        self.write(value, &mut out)?;
        out.finish()
    }

    /// [`Self::written`], noting in `orders` the order of each map it
    /// finished ordering, so a caller that writes the value itself does not
    /// find that order again.
    fn written_recording_with_scratch<S: Sink + ?Sized>(
        &self,
        value: &Enc,
        limits: Limits,
        orders: &mut Orders,
        scratch: &mut Scratch<'_, '_, S>,
    ) -> Option<Vec<u8>> {
        let mut out = Out::new(limits.max_bytes());
        let mut tasks = Vec::new();
        scratch.push(&mut tasks, Task::Value(value))?;
        self.run(tasks, &mut out, Some(orders), scratch)?;
        out.finish()
    }

    /// The RFC 8785 bytes of the object of `members` and the member `name`,
    /// whose value is the RFC 8785 bytes `bytes`, when they can be written
    /// directly within `limits`.
    ///
    /// `None` when the object has no encoding or exceeds `limits`: the
    /// caller's own encoding of it then decides the refusal.
    pub fn object_with(
        &self,
        members: &[(&'static str, Enc)],
        name: &'static str,
        bytes: &[u8],
        limits: Limits,
    ) -> Option<Vec<u8>> {
        let mut out = Out::new(limits.max_bytes());
        let mut tasks = vec![Task::ObjectStart];
        for (index, (name, value)) in members.iter().enumerate() {
            tasks.push(Task::Member(name, index > 0));
            tasks.push(Task::Value(value));
            tasks.push(Task::MemberEnd(name));
        }
        tasks.push(Task::Member(name, !members.is_empty()));
        tasks.push(Task::Bytes(bytes));
        tasks.push(Task::MemberEnd(name));
        tasks.push(Task::ObjectEnd);
        tasks.reverse();
        self.run(tasks, &mut out, None, &mut Scratch::<Vec<u8>>::unreserved())?;
        out.finish()
    }

    fn write(&self, value: &Enc, out: &mut Out) -> Option<()> {
        self.run(
            vec![Task::Value(value)],
            out,
            None,
            &mut Scratch::<Vec<u8>>::unreserved(),
        )
    }

    /// Runs `tasks` (the last is next), writing into `out`. A work list
    /// stands in for the recursion over the nesting of values, so the depth
    /// of a tree, of the maps nested through map keys included, costs heap
    /// and never thread stack.
    fn run<'a, S: Sink + ?Sized>(
        &self,
        mut tasks: Vec<Task<'a>>,
        out: &mut Out,
        mut orders: Option<&mut Orders>,
        scratch: &mut Scratch<'_, '_, S>,
    ) -> Option<()> {
        let bound = out.bound;
        // The buffers of the keys being written, above `out`.
        let mut buffers: Vec<Out> = Vec::new();
        let mut frames: Vec<ObjectFrame> = Vec::new();
        // The bytes of the keys written for the maps being written.
        let mut keys: Vec<Vec<u8>> = Vec::new();
        while let Some(task) = tasks.pop() {
            scratch.work(1)?;
            let current = match buffers.last_mut() {
                Some(buffer) => buffer,
                None => &mut *out,
            };
            // The tasks of one value in writing order; pushed reversed.
            let mut ordered: Vec<Task<'a>> = Vec::new();
            match task {
                Task::Lit(bytes) => current.push(bytes, scratch)?,
                Task::Bytes(bytes) => current.push(bytes, scratch)?,
                Task::Owned(bytes) => current.push(&bytes, scratch)?,
                Task::ObjectStart => {
                    current.push(b"{", scratch)?;
                    scratch.push(
                        &mut frames,
                        ObjectFrame {
                            start: current.bytes.len(),
                            from: 0,
                            spans: Vec::new(),
                        },
                    )?;
                }
                Task::Member(name, after_member) => {
                    if after_member {
                        current.push(b",", scratch)?;
                    }
                    frames.last_mut()?.from = current.bytes.len();
                    Self::string(name, current, scratch)?;
                    current.push(b":", scratch)?;
                }
                Task::MemberEnd(name) => {
                    let frame = frames.last_mut()?;
                    scratch.push(&mut frame.spans, (name, frame.from, current.bytes.len()))?;
                }
                Task::ObjectEnd => {
                    let ObjectFrame {
                        start, mut spans, ..
                    } = frames.pop()?;
                    let mut sorted = true;
                    for pair in spans.windows(2) {
                        let [left, right] = pair else {
                            return None;
                        };
                        scratch
                            .work(left.0.len().saturating_add(right.0.len()).saturating_add(1))?;
                        if !cmp_names(left.0, right.0).is_lt() {
                            sorted = false;
                            break;
                        }
                    }
                    if !sorted {
                        scratch.sorted(
                            &mut spans,
                            |left, right| {
                                left.0.len().saturating_add(right.0.len()).saturating_add(1)
                            },
                            |left, right| cmp_names(left.0, right.0),
                        )?;
                        // Two members with one name have no encoding.
                        for pair in spans.windows(2) {
                            let [left, right] = pair else {
                                return None;
                            };
                            scratch.work(left.0.len().min(right.0.len()).saturating_add(1))?;
                            if left.0 == right.0 {
                                return None;
                            }
                        }
                        let mut written = Vec::new();
                        scratch
                            .extend(&mut written, current.bytes.get(start..)?.iter().copied())?;
                        current.bytes.truncate(start);
                        for (index, (_, from, to)) in spans.iter().enumerate() {
                            if index > 0 {
                                current.push(b",", scratch)?;
                            }
                            current.push(written.get(from - start..to - start)?, scratch)?;
                        }
                    }
                    current.push(b"}", scratch)?;
                }
                Task::KeyBegin => scratch.push(&mut buffers, Out::new(bound))?,
                Task::KeyEnd => scratch.push(&mut keys, buffers.pop()?.bytes)?,
                Task::MapEnd(entries) => {
                    let from = keys.len().checked_sub(entries.len())?;
                    let mut keyed: Vec<(Vec<u8>, usize)> = Vec::new();
                    for (index, bytes) in keys.drain(from..).enumerate() {
                        scratch.push(&mut keyed, (bytes, index))?;
                    }
                    scratch.sorted(
                        &mut keyed,
                        |left, right| left.0.len().min(right.0.len()).saturating_add(1),
                        |left, right| left.0.cmp(&right.0),
                    )?;
                    if let Some(orders) = orders.as_deref_mut() {
                        let id: *const [(Enc, Enc)] = entries;
                        let mut retained = Vec::new();
                        scratch.extend(&mut retained, keyed.iter().map(|(_, index)| *index))?;
                        orders.insert(id, retained, scratch)?;
                    }
                    scratch.push(&mut ordered, Task::Lit(b"{\"entries\":["))?;
                    for (position, (key, index)) in keyed.into_iter().enumerate() {
                        scratch.push(
                            &mut ordered,
                            Task::Lit(if position > 0 {
                                b",{\"key\":"
                            } else {
                                b"{\"key\":"
                            }),
                        )?;
                        scratch.push(&mut ordered, Task::Owned(key))?;
                        scratch.push(&mut ordered, Task::Lit(b",\"value\":"))?;
                        scratch.push(&mut ordered, Task::Value(&entries.get(index)?.1))?;
                        scratch.push(&mut ordered, Task::Lit(b"}"))?;
                    }
                    scratch.push(&mut ordered, Task::Lit(b"],\"type\":\"map\"}"))?;
                }
                Task::Value(value) => match value {
                    Enc::Null => current.push(b"null", scratch)?,
                    Enc::Bool(true) => current.push(b"true", scratch)?,
                    Enc::Bool(false) => current.push(b"false", scratch)?,
                    Enc::Str(text) => Self::string(text, current, scratch)?,
                    Enc::Array(items) => {
                        scratch.push(&mut ordered, Task::Lit(b"["))?;
                        for (index, item) in items.iter().enumerate() {
                            if index > 0 {
                                scratch.push(&mut ordered, Task::Lit(b","))?;
                            }
                            scratch.push(&mut ordered, Task::Value(item))?;
                        }
                        scratch.push(&mut ordered, Task::Lit(b"]"))?;
                    }
                    Enc::Node(key) => {
                        Self::identity(
                            &self.nodes,
                            key,
                            &BorrowedIdentity::Node(key),
                            current,
                            scratch,
                        )?;
                    }
                    Enc::Effective(id) => Self::identity(
                        &self.effective,
                        id,
                        &BorrowedIdentity::Effective(id),
                        current,
                        scratch,
                    )?,
                    Enc::Declaration(key) => Self::identity(
                        &self.declarations,
                        key,
                        &BorrowedIdentity::Declaration(key),
                        current,
                        scratch,
                    )?,
                    Enc::Shared(shared) => match &shared.bytes {
                        Some(bytes) => current.push(bytes, scratch)?,
                        None => scratch.push(&mut ordered, Task::Value(&shared.value))?,
                    },
                    Enc::Object(members) => {
                        scratch.push(&mut ordered, Task::ObjectStart)?;
                        for (index, (name, item)) in members.iter().enumerate() {
                            scratch.push(&mut ordered, Task::Member(name, index > 0))?;
                            scratch.push(&mut ordered, Task::Value(item))?;
                            scratch.push(&mut ordered, Task::MemberEnd(name))?;
                        }
                        scratch.push(&mut ordered, Task::ObjectEnd)?;
                    }
                    Enc::Map(entries) => match entries.as_slice() {
                        [] => scratch.push(
                            &mut ordered,
                            Task::Lit(b"{\"entries\":[],\"type\":\"map\"}"),
                        )?,
                        // One entry needs no order, so its key is written in
                        // place and its bytes are not kept.
                        [(key, item)] => {
                            scratch.push(&mut ordered, Task::Lit(b"{\"entries\":[{\"key\":"))?;
                            scratch.push(&mut ordered, Task::Value(key))?;
                            scratch.push(&mut ordered, Task::Lit(b",\"value\":"))?;
                            scratch.push(&mut ordered, Task::Value(item))?;
                            scratch.push(&mut ordered, Task::Lit(b"}],\"type\":\"map\"}"))?;
                        }
                        _ => {
                            for (key, _) in entries {
                                scratch.push(&mut ordered, Task::KeyBegin)?;
                                scratch.push(&mut ordered, Task::Value(key))?;
                                scratch.push(&mut ordered, Task::KeyEnd)?;
                            }
                            scratch.push(&mut ordered, Task::MapEnd(entries))?;
                        }
                    },
                    Enc::Unencodable(_) => return None,
                    Enc::Json(_) => return None,
                },
            }
            scratch.extend(&mut tasks, ordered.into_iter().rev())?;
        }
        Some(())
    }

    fn string<S: Sink + ?Sized>(
        text: &str,
        out: &mut Out,
        scratch: &mut Scratch<'_, '_, S>,
    ) -> Option<()> {
        scratch.work(text.len())?;
        if text
            .bytes()
            .all(|byte| byte != b'"' && byte != b'\\' && byte >= 0x20)
        {
            out.push(b"\"", scratch)?;
            out.push(text.as_bytes(), scratch)?;
            out.push(b"\"", scratch)
        } else {
            let bytes = scratch.bytes(&Text(text), Limits::new(out.bound))?;
            out.push(&bytes, scratch)
        }
    }

    /// An identity's bytes, encoded on first use and reused after.
    fn identity<K: Clone + Eq + std::hash::Hash, E: Encode, S: Sink + ?Sized>(
        memo: &RwLock<HashMap<K, Arc<[u8]>>>,
        key: &K,
        leaf: &E,
        out: &mut Out,
        scratch: &mut Scratch<'_, '_, S>,
    ) -> Option<()> {
        if scratch.writer.is_some() {
            let bytes = scratch.bytes(leaf, Limits::new(out.bound))?;
            return out.push(&bytes, scratch);
        }
        let known = memo
            .read()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(key)
            .cloned();
        let bytes = match known {
            Some(bytes) => bytes,
            None => {
                // The leaf alone must fit within the caller's output bound;
                // otherwise writing it into `out` cannot succeed. Keep the
                // bound here so an oversized identity is refused before its
                // complete byte representation is materialized.
                let bytes: Arc<[u8]> = filament_canonical::to_vec(leaf, Limits::new(out.bound))
                    .ok()?
                    .into();
                memo.write()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .insert(key.clone(), Arc::clone(&bytes));
                bytes
            }
        };
        out.push(&bytes, scratch)
    }
}

/// The value of an [`Enc::Shared`] and its RFC 8785 bytes, `None` when it
/// has no encoding (writing it then refuses as the value does).
#[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct SharedEnc {
    value: Enc,
    bytes: Option<Arc<[u8]>>,
}

impl Enc {
    /// Construct a shared value with caller-supplied bytes for test fixtures.
    #[cfg(feature = "test-support")]
    pub fn shared_with_bytes(value: Enc, bytes: Option<Vec<u8>>) -> Self {
        Self::Shared(Arc::new(SharedEnc {
            value,
            bytes: bytes.map(Arc::from),
        }))
    }

    /// A value with canonical bytes already produced under its caller's
    /// admission limit. The canonicalizer can reuse these bytes when this
    /// value is embedded in a larger key.
    pub(crate) fn shared_admitted(value: Enc, bytes: Arc<[u8]>) -> Self {
        Self::Shared(Arc::new(SharedEnc {
            value,
            bytes: Some(bytes),
        }))
    }

    /// `value` as an [`Enc::Shared`], its bytes written once now.
    pub fn shared(value: Enc) -> Self {
        let bytes = Canonicalizer::default()
            .to_vec(&value, Limits::new(u64::MAX))
            .ok()
            .map(Arc::from);
        Self::Shared(Arc::new(SharedEnc { value, bytes }))
    }

    /// Construct a text node from a string-like value.
    pub fn text(value: impl Into<String>) -> Self {
        Self::Str(value.into())
    }

    /// `{"type": tag, ...members}`.
    pub fn tagged(tag: &str, mut members: Vec<(&'static str, Enc)>) -> Self {
        members.push(("type", Self::text(tag)));
        Self::Object(members)
    }

    /// This value's canonical RFC 8785 text.
    ///
    /// # Errors
    ///
    /// [`Error`] when the tree holds an unencodable value or exceeds `limits`.
    pub fn canonical_text(&self, limits: Limits) -> Result<String, Error> {
        let bytes = filament_canonical::to_vec(self, limits)?;
        String::from_utf8(bytes).map_err(|_| Error::Serialize("canonical text is UTF-8".into()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonicalizer_reuses_pre_admitted_shared_bytes() {
        let value = Enc::Declaration(filament_checked::key::DeclarationKey {
            package: "p".to_owned(),
            node: "n".repeat(2 * 1024 * 1024),
        });
        let cached: Arc<[u8]> = filament_canonical::to_vec(&value, Limits::new(u64::MAX))
            .expect("the admitted context encodes")
            .into();
        let expected = cached.to_vec();
        let max_bytes = u64::try_from(cached.len()).expect("encoded context length fits u64");
        let shared = Enc::shared_admitted(value, cached);
        let mut result = None;

        let measured = allocation_counter::measure(|| {
            result = Some(Canonicalizer::default().to_vec(&shared, Limits::new(max_bytes)));
        });

        assert_eq!(
            result
                .expect("the measured write stores its result")
                .unwrap(),
            expected
        );
        assert!(
            measured.bytes_total < max_bytes + 256 * 1024,
            "shared bytes were materialized again: {} bytes for {max_bytes} cached bytes",
            measured.bytes_total
        );
    }
}
