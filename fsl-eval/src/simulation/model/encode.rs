// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120 "State, state key and anchor" and "Applications and transition
//! identities": FSpec FR-181's typed canonical form of a model state, of a
//! value and of a transition identity.
//!
//! A value, key or identity is built as an owned [`Enc`] tree and written
//! through `filament-canonical`'s event writer, or by [`Canonicalizer`] straight
//! to the same RFC 8785 bytes. The tree's depth follows the nesting of the
//! declared value types, so a recursive record makes it as deep as the value
//! it holds: building, writing and dropping it use heap work lists, and
//! [`Canonicalizer`] writes with a work list as well; comparing and cloning
//! use heap work lists too.

use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::sync::{Arc, Mutex, RwLock};

use filament_canonical::{Encode, Error, Limits, Sink, Writer};
use filament_exact::{
    EffectiveId, FieldValue, NodeKey, ObjectReference, OriginalDeclarationKey, PathSegmentView,
    UniverseId, Value, ValueType,
};
use filament_semantic_value::declaration::{CompositeDeclaration, CompositeShape, TypeEnvironment};
use fsl_foundation::node_wire::node_key_from_json;
use serde_json::Value as Json;

use filament_checked::key::DeclarationKey;
use fsl_semantics::model::state::{ModelState, StateField, StateModel};
use fsl_semantics::source::PlaceStep;
use fsl_semantics::source::{EnumBinding, VariantTypeDeclaration};
use ix_trace_rs::implements;

pub(in crate::simulation) mod bounded;
mod projection;

/// One JSON value in FR-181's typed canonical form, before it is written.
pub(crate) enum Enc {
    Null,
    Bool(bool),
    Str(String),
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
    /// A declaration's identity text ([`declaration_text`]) as a string.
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

impl Encode for Enc {
    /// Writes the tree with an explicit step stack, so the depth of a
    /// recursive record (FR-262 Behavior 1, 3 and 4) costs heap and never
    /// thread stack. A map's keys are encoded to order the entries, by
    /// [`Canonicalizer`]'s work list: a map nested through a map key costs
    /// no native frame either, and a map of one entry or none needs no key
    /// bytes at all.
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        let limits = Limits::new(u64::MAX);
        let canonical = Canonicalizer::default();
        let mut orders = Orders::new();
        let mut steps = vec![Step::Value(self)];
        while let Some(step) = steps.pop() {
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
                Self::Json(value) => value.encode_into(writer)?,
                Self::Array(items) => {
                    events.push(Step::BeginArray);
                    events.extend(items.iter().map(Step::Value));
                    events.push(Step::EndArray);
                }
                Self::Node(key) => BorrowedIdentity::Node(key).encode_into(writer)?,
                Self::Effective(id) => BorrowedIdentity::Effective(id).encode_into(writer)?,
                Self::Shared(shared) => events.push(Step::Value(&shared.value)),
                Self::Declaration(key) => BorrowedIdentity::Declaration(key).encode_into(writer)?,
                Self::Object(members) => {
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
                    let id: *const [(Enc, Enc)] = entries.as_slice();
                    // Only an order among several entries needs the bytes of
                    // a key. A map nested in a key had its order found with
                    // that key's bytes, so it is not encoded again.
                    let order: Vec<usize> = match orders.get(&id) {
                        Some(order) => order.clone(),
                        None if entries.len() > 1 => {
                            let mut keyed: Vec<(Vec<u8>, usize)> = entries
                                .iter()
                                .enumerate()
                                .map(|(index, (key, _))| {
                                    let bytes = canonical
                                        .written_recording(key, limits, &mut orders)
                                        .unwrap_or_default();
                                    (bytes, index)
                                })
                                .collect();
                            keyed.sort_by(|left, right| left.0.cmp(&right.0));
                            keyed.into_iter().map(|(_, index)| index).collect()
                        }
                        None => (0..entries.len()).collect(),
                    };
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
                Self::Unencodable(what) => return Err(unencodable(what)),
            }
            steps.extend(events.into_iter().rev());
        }
        Ok(())
    }
}

impl Drop for Enc {
    /// Dismantles a deep tree with a work list: the derived drop recurses
    /// once per nesting level and overflows the stack on a recursive record.
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        fsl_foundation::walk::drop_children(self, take_children);
    }
}

/// Move the children of `value` onto `pending`, leaving it shallow.
fn take_children(value: &mut Enc, pending: &mut Vec<Enc>) {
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

impl Clone for Enc {
    /// Clones with a work list: a derived clone recurses once per nesting
    /// level and overflows the stack on a recursive record.
    fn clone(&self) -> Self {
        let mut steps = vec![CloneStep::Enter(self)];
        // The clones of finished children, in order, awaiting their parent.
        let mut built: Vec<Enc> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                CloneStep::Enter(value) => match value {
                    Self::Null => built.push(Self::Null),
                    Self::Bool(flag) => built.push(Self::Bool(*flag)),
                    Self::Str(text) => built.push(Self::Str(text.clone())),
                    Self::Node(key) => built.push(Self::Node(key.clone())),
                    Self::Effective(id) => built.push(Self::Effective(id.clone())),
                    Self::Shared(shared) => built.push(Self::Shared(Arc::clone(shared))),
                    Self::Declaration(key) => built.push(Self::Declaration(key.clone())),
                    Self::Json(value) => built.push(Self::Json(value.clone())),
                    Self::Unencodable(what) => built.push(Self::Unencodable(what)),
                    Self::Array(items) => {
                        steps.push(CloneStep::Build(value));
                        steps.extend(items.iter().rev().map(CloneStep::Enter));
                    }
                    Self::Object(members) => {
                        steps.push(CloneStep::Build(value));
                        steps.extend(members.iter().rev().map(|(_, item)| CloneStep::Enter(item)));
                    }
                    Self::Map(entries) => {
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
    Bytes(&'a Option<Vec<u8>>, &'a Option<Vec<u8>>),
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
    fn compare_pair_selected<'a>(
        &'a self,
        other: &'a Self,
        steps: &mut Vec<CompareStep<'a>>,
        walk: Option<&super::walk::Walk<'_, '_>>,
    ) -> Result<Ordering, crate::simulation::ExpansionStop> {
        equality_work(walk, 1)?;
        // The original steps in comparison order, pushed reversed.
        let mut ordered: Vec<CompareStep<'a>> = Vec::new();
        match (self, other) {
            (Self::Null, Self::Null) => return Ok(Ordering::Equal),
            (Self::Bool(left), Self::Bool(right)) => return Ok(left.cmp(right)),
            (Self::Str(left), Self::Str(right)) => {
                return compare_bytes(walk, left.as_bytes(), right.as_bytes())
            }
            (Self::Node(left), Self::Node(right)) => return compare_nodes(walk, left, right),
            (Self::Effective(left), Self::Effective(right)) => {
                if left.owner_chain().len() != right.owner_chain().len() {
                    return Ok(left.cmp(right));
                }
                if let Some(walk) = walk {
                    for original in left.owner_chain().iter().chain(right.owner_chain()) {
                        equality_work(Some(walk), 1)?;
                        equality_size_work(Some(walk), original.package().len())?;
                        equality_size_work(Some(walk), original.node().len())?;
                    }
                }
                return Ok(left.cmp(right));
            }
            (Self::Declaration(left), Self::Declaration(right)) => {
                let package =
                    compare_bytes(walk, left.package.as_bytes(), right.package.as_bytes())?;
                return if package.is_eq() {
                    compare_bytes(walk, left.node.as_bytes(), right.node.as_bytes())
                } else {
                    Ok(package)
                };
            }
            (Self::Unencodable(left), Self::Unencodable(right)) => {
                return compare_bytes(walk, left.as_bytes(), right.as_bytes())
            }
            (Self::Array(left), Self::Array(right)) => {
                equality_pairs_room(walk, &mut ordered, left.len().min(right.len()))?;
                ordered.extend(left.iter().zip(right).map(|(l, r)| CompareStep::Pair(l, r)));
                equality_pairs_room(walk, &mut ordered, 1)?;
                ordered.push(CompareStep::Settled(left.len().cmp(&right.len())));
            }
            (Self::Object(left), Self::Object(right)) => {
                for ((left_name, left), (right_name, right)) in left.iter().zip(right) {
                    let order = compare_bytes(walk, left_name.as_bytes(), right_name.as_bytes())?;
                    equality_pairs_room(walk, &mut ordered, 2)?;
                    ordered.push(CompareStep::Settled(order));
                    ordered.push(CompareStep::Pair(left, right));
                }
                equality_pairs_room(walk, &mut ordered, 1)?;
                ordered.push(CompareStep::Settled(left.len().cmp(&right.len())));
            }
            (Self::Map(left), Self::Map(right)) => {
                for ((left_key, left), (right_key, right)) in left.iter().zip(right) {
                    equality_pairs_room(walk, &mut ordered, 2)?;
                    ordered.push(CompareStep::Pair(left_key, right_key));
                    ordered.push(CompareStep::Pair(left, right));
                }
                equality_pairs_room(walk, &mut ordered, 1)?;
                ordered.push(CompareStep::Settled(left.len().cmp(&right.len())));
            }
            (Self::Shared(left), Self::Shared(right)) => {
                equality_pairs_room(walk, &mut ordered, 2)?;
                ordered.push(CompareStep::Pair(&left.value, &right.value));
                ordered.push(CompareStep::Bytes(&left.bytes, &right.bytes));
            }
            (left, right) => return Ok(left.rank().cmp(&right.rank())),
        }
        equality_pairs_room(walk, steps, ordered.len())?;
        steps.extend(ordered.into_iter().rev());
        Ok(Ordering::Equal)
    }

    fn cmp_selected(
        &self,
        other: &Self,
        walk: Option<&super::walk::Walk<'_, '_>>,
    ) -> Result<Ordering, crate::simulation::ExpansionStop> {
        let mut steps = Vec::new();
        let first = self.compare_pair_selected(other, &mut steps, walk)?;
        if first.is_ne() {
            return Ok(first);
        }
        while let Some(step) = steps.pop() {
            equality_work(walk, 1)?;
            let ordering = match step {
                CompareStep::Pair(left, right) => {
                    left.compare_pair_selected(right, &mut steps, walk)?
                }
                CompareStep::Settled(ordering) => ordering,
                CompareStep::Bytes(left, right) => match (left, right) {
                    (Some(left), Some(right)) => compare_bytes(walk, left, right)?,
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
        self.cmp_selected(other, None)
            .expect("ordinary Enc comparison has no diagnostic admission")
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
    Bytes(&'a Option<Vec<u8>>),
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
                Self::Node(key) => write!(out, "Node({key:?})")?,
                Self::Effective(id) => write!(out, "Effective({id:?})")?,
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
/// It is `pub` inside this crate-private module so that
/// [`MemoryModel::key_bytes`](crate::simulation::protocol::MemoryModel::key_bytes)
/// can take it while no other crate can name it, and so cannot override
/// that method.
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
    fn push(&mut self, bytes: &[u8]) -> Option<()> {
        let length = u64::try_from(self.bytes.len().checked_add(bytes.len())?).ok()?;
        if length > self.bound {
            return None;
        }
        self.bytes.try_reserve(bytes.len()).ok()?;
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
type Orders = HashMap<*const [(Enc, Enc)], Vec<usize>>;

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
    pub(crate) fn to_vec(&self, value: &Enc, limits: Limits) -> Result<Vec<u8>, Error> {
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
    pub(crate) fn written(&self, value: &Enc, limits: Limits) -> Option<Vec<u8>> {
        let mut out = Out::new(limits.max_bytes());
        self.write(value, &mut out)?;
        out.finish()
    }

    /// [`Self::written`], noting in `orders` the order of each map it
    /// finished ordering, so a caller that writes the value itself does not
    /// find that order again.
    fn written_recording(
        &self,
        value: &Enc,
        limits: Limits,
        orders: &mut Orders,
    ) -> Option<Vec<u8>> {
        let mut out = Out::new(limits.max_bytes());
        self.run(vec![Task::Value(value)], &mut out, Some(orders))?;
        out.finish()
    }

    /// The RFC 8785 bytes of the object of `members` and the member `name`,
    /// whose value is the RFC 8785 bytes `bytes`, when they can be written
    /// directly within `limits`.
    ///
    /// `None` when the object has no encoding or exceeds `limits`: the
    /// caller's own encoding of it then decides the refusal.
    pub(crate) fn object_with(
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
        self.run(tasks, &mut out, None)?;
        out.finish()
    }

    fn write(&self, value: &Enc, out: &mut Out) -> Option<()> {
        self.run(vec![Task::Value(value)], out, None)
    }

    /// Runs `tasks` (the last is next), writing into `out`. A work list
    /// stands in for the recursion over the nesting of values, so the depth
    /// of a tree, of the maps nested through map keys included, costs heap
    /// and never thread stack.
    fn run<'a>(
        &self,
        mut tasks: Vec<Task<'a>>,
        out: &mut Out,
        mut orders: Option<&mut Orders>,
    ) -> Option<()> {
        let bound = out.bound;
        // The buffers of the keys being written, above `out`.
        let mut buffers: Vec<Out> = Vec::new();
        let mut frames: Vec<ObjectFrame> = Vec::new();
        // The bytes of the keys written for the maps being written.
        let mut keys: Vec<Vec<u8>> = Vec::new();
        while let Some(task) = tasks.pop() {
            let current = match buffers.last_mut() {
                Some(buffer) => buffer,
                None => &mut *out,
            };
            // The tasks of one value in writing order; pushed reversed.
            let mut ordered: Vec<Task<'a>> = Vec::new();
            match task {
                Task::Lit(bytes) => current.push(bytes)?,
                Task::Bytes(bytes) => current.push(bytes)?,
                Task::Owned(bytes) => current.push(&bytes)?,
                Task::ObjectStart => {
                    current.push(b"{")?;
                    frames.push(ObjectFrame {
                        start: current.bytes.len(),
                        from: 0,
                        spans: Vec::new(),
                    });
                }
                Task::Member(name, after_member) => {
                    if after_member {
                        current.push(b",")?;
                    }
                    frames.last_mut()?.from = current.bytes.len();
                    Self::string(name, current)?;
                    current.push(b":")?;
                }
                Task::MemberEnd(name) => {
                    let frame = frames.last_mut()?;
                    frame.spans.push((name, frame.from, current.bytes.len()));
                }
                Task::ObjectEnd => {
                    let ObjectFrame {
                        start, mut spans, ..
                    } = frames.pop()?;
                    if !spans.windows(2).all(
                        |pair| matches!(pair, [left, right] if cmp_names(left.0, right.0).is_lt()),
                    ) {
                        spans.sort_by(|left, right| cmp_names(left.0, right.0));
                        // Two members with one name have no encoding.
                        if spans
                            .windows(2)
                            .any(|pair| matches!(pair, [left, right] if left.0 == right.0))
                        {
                            return None;
                        }
                        let written = current.bytes.split_off(start);
                        for (index, (_, from, to)) in spans.iter().enumerate() {
                            if index > 0 {
                                current.push(b",")?;
                            }
                            current.push(written.get(from - start..to - start)?)?;
                        }
                    }
                    current.push(b"}")?;
                }
                Task::KeyBegin => buffers.push(Out::new(bound)),
                Task::KeyEnd => keys.push(buffers.pop()?.bytes),
                Task::MapEnd(entries) => {
                    let from = keys.len().checked_sub(entries.len())?;
                    let mut keyed: Vec<(Vec<u8>, usize)> =
                        keys.split_off(from).into_iter().zip(0..).collect();
                    keyed.sort_by(|left, right| left.0.cmp(&right.0));
                    if let Some(orders) = orders.as_deref_mut() {
                        let id: *const [(Enc, Enc)] = entries;
                        orders.insert(id, keyed.iter().map(|(_, index)| *index).collect());
                    }
                    ordered.push(Task::Lit(b"{\"entries\":["));
                    for (position, (key, index)) in keyed.into_iter().enumerate() {
                        ordered.push(Task::Lit(if position > 0 {
                            b",{\"key\":"
                        } else {
                            b"{\"key\":"
                        }));
                        ordered.push(Task::Owned(key));
                        ordered.push(Task::Lit(b",\"value\":"));
                        ordered.push(Task::Value(&entries.get(index)?.1));
                        ordered.push(Task::Lit(b"}"));
                    }
                    ordered.push(Task::Lit(b"],\"type\":\"map\"}"));
                }
                Task::Value(value) => match value {
                    Enc::Null => current.push(b"null")?,
                    Enc::Bool(true) => current.push(b"true")?,
                    Enc::Bool(false) => current.push(b"false")?,
                    Enc::Str(text) => Self::string(text, current)?,
                    Enc::Array(items) => {
                        ordered.push(Task::Lit(b"["));
                        for (index, item) in items.iter().enumerate() {
                            if index > 0 {
                                ordered.push(Task::Lit(b","));
                            }
                            ordered.push(Task::Value(item));
                        }
                        ordered.push(Task::Lit(b"]"));
                    }
                    Enc::Node(key) => {
                        Self::identity(&self.nodes, key, &BorrowedIdentity::Node(key), current)?;
                    }
                    Enc::Effective(id) => Self::identity(
                        &self.effective,
                        id,
                        &BorrowedIdentity::Effective(id),
                        current,
                    )?,
                    Enc::Declaration(key) => Self::identity(
                        &self.declarations,
                        key,
                        &BorrowedIdentity::Declaration(key),
                        current,
                    )?,
                    Enc::Shared(shared) => match &shared.bytes {
                        Some(bytes) => current.push(bytes)?,
                        None => ordered.push(Task::Value(&shared.value)),
                    },
                    Enc::Object(members) => {
                        ordered.push(Task::ObjectStart);
                        for (index, (name, item)) in members.iter().enumerate() {
                            ordered.push(Task::Member(name, index > 0));
                            ordered.push(Task::Value(item));
                            ordered.push(Task::MemberEnd(name));
                        }
                        ordered.push(Task::ObjectEnd);
                    }
                    Enc::Map(entries) => match entries.as_slice() {
                        [] => ordered.push(Task::Lit(b"{\"entries\":[],\"type\":\"map\"}")),
                        // One entry needs no order, so its key is written in
                        // place and its bytes are not kept.
                        [(key, item)] => {
                            ordered.push(Task::Lit(b"{\"entries\":[{\"key\":"));
                            ordered.push(Task::Value(key));
                            ordered.push(Task::Lit(b",\"value\":"));
                            ordered.push(Task::Value(item));
                            ordered.push(Task::Lit(b"}],\"type\":\"map\"}"));
                        }
                        _ => {
                            for (key, _) in entries {
                                ordered.push(Task::KeyBegin);
                                ordered.push(Task::Value(key));
                                ordered.push(Task::KeyEnd);
                            }
                            ordered.push(Task::MapEnd(entries));
                        }
                    },
                    Enc::Unencodable(_) => return None,
                    Enc::Json(_) => return None,
                },
            }
            tasks.extend(ordered.into_iter().rev());
        }
        Some(())
    }

    fn string(text: &str, out: &mut Out) -> Option<()> {
        if text
            .bytes()
            .all(|byte| byte != b'"' && byte != b'\\' && byte >= 0x20)
        {
            out.push(b"\"")?;
            out.push(text.as_bytes())?;
            out.push(b"\"")
        } else {
            out.push(&filament_canonical::to_vec(&Text(text), Limits::new(out.bound)).ok()?)
        }
    }

    /// An identity's bytes, encoded on first use and reused after.
    fn identity<K: Clone + Eq + std::hash::Hash, E: Encode>(
        memo: &RwLock<HashMap<K, Arc<[u8]>>>,
        key: &K,
        leaf: &E,
        out: &mut Out,
    ) -> Option<()> {
        let known = memo
            .read()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(key)
            .cloned();
        let bytes = match known {
            Some(bytes) => bytes,
            None => {
                let bytes: Arc<[u8]> = filament_canonical::to_vec(leaf, Limits::new(u64::MAX))
                    .ok()?
                    .into();
                memo.write()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .insert(key.clone(), Arc::clone(&bytes));
                bytes
            }
        };
        out.push(&bytes)
    }
}

/// The value of an [`Enc::Shared`] and its RFC 8785 bytes, `None` when it
/// has no encoding (writing it then refuses as the value does).
#[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct SharedEnc {
    value: Enc,
    bytes: Option<Vec<u8>>,
}

impl Enc {
    /// `value` as an [`Enc::Shared`], its bytes written once now.
    pub(crate) fn shared(value: Enc) -> Self {
        let bytes = Canonicalizer::default()
            .to_vec(&value, Limits::new(u64::MAX))
            .ok();
        Self::Shared(Arc::new(SharedEnc { value, bytes }))
    }

    pub(crate) fn text(value: impl Into<String>) -> Self {
        Self::Str(value.into())
    }

    /// `{"type": tag, ...members}`.
    pub(crate) fn tagged(tag: &str, mut members: Vec<(&'static str, Enc)>) -> Self {
        members.push(("type", Self::text(tag)));
        Self::Object(members)
    }

    /// This value's canonical RFC 8785 text.
    ///
    /// # Errors
    ///
    /// [`Error`] when the tree holds an unencodable value or exceeds `limits`.
    pub(crate) fn canonical_text(&self, limits: Limits) -> Result<String, Error> {
        let bytes = filament_canonical::to_vec(self, limits)?;
        String::from_utf8(bytes).map_err(|_| Error::Serialize("canonical text is UTF-8".into()))
    }
}

/// The state key an engine encodes: FR-181's `simulation-state` envelope.
pub struct ModelKey(
    pub(super) ModelKeyValue,
    #[cfg(feature = "engine-probe")] pub(super) Option<Arc<dyn super::probe::ModelWorkObserver>>,
);

pub(super) enum ModelKeyValue {
    Tree(Enc),
    Canonical(Arc<filament_canonical::Document>),
}

impl Encode for ModelKeyValue {
    #[implements("FR-120-AC-4")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        match self {
            Self::Tree(tree) => tree.encode_into(writer),
            Self::Canonical(document) => document.root().encode_into(writer),
        }
    }
}

impl ModelKey {
    /// Retains a canonical document whose members the caller already computed.
    ///
    /// The caller owns its admission, accounting and model-state provenance.
    /// This constructor stores the supplied handle without reading a model or
    /// deriving, parsing or validating a key.
    pub(crate) fn from_canonical_document(document: Arc<filament_canonical::Document>) -> Self {
        Self(
            ModelKeyValue::Canonical(document),
            #[cfg(feature = "engine-probe")]
            None,
        )
    }
}

impl Encode for ModelKey {
    #[implements("FR-120-AC-4")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        #[cfg(feature = "engine-probe")]
        if let Some(observer) = &self.1 {
            observer.record(super::probe::ModelWorkEvent::TreeStateEncode, 1);
        }
        self.0.encode_into(writer)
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
            Self::Node(key) => fsl_foundation::node_wire::encode_node_key(key, writer),
            Self::Effective(id) => write_effective(writer, id),
            Self::Declaration(key) => match declaration_text(key, Limits::new(u64::MAX)) {
                Ok(text) => writer.string(&text),
                Err(_) => Err(unencodable(UNENCODABLE_DECLARATION)),
            },
        }
    }
}

/// The one declaration-record projection, used as an owned tree or borrowed
/// canonical events before its text is embedded as a string value.
fn declaration_members<'a>(key: DeclarationRecord<'a>) -> [(&'static str, &'a str); 2] {
    [("node", key.node), ("package", key.package)]
}

#[derive(Clone, Copy)]
struct DeclarationRecord<'a> {
    package: &'a str,
    node: &'a str,
}

impl<'a> DeclarationRecord<'a> {
    fn of_key(key: &'a DeclarationKey) -> Self {
        Self {
            package: &key.package,
            node: &key.node,
        }
    }

    fn of_node(key: &'a NodeKey) -> Option<Self> {
        match Self::of_node_with_work(key, &mut || Ok::<_, core::convert::Infallible>(())) {
            Ok(record) => record,
            Err(never) => match never {},
        }
    }

    fn of_node_with_work<E>(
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

    fn text(self, limits: Limits) -> Result<String, Error> {
        let bytes = filament_canonical::to_vec(&self, limits)?;
        String::from_utf8(bytes).map_err(|_| Error::Serialize("canonical text is UTF-8".into()))
    }
}

impl Encode for DeclarationRecord<'_> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        projection::write_declaration(writer, *self)
    }
}

/// Write `id` as FR-201's recursive record, outermost owner last, one loop
/// iteration per level: the writer's own nesting is the only depth.
fn write_effective<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    id: &EffectiveId,
) -> Result<(), Error> {
    projection::write_effective(writer, id)
}

/// A declaration's identity text: the RFC 8785 text of its
/// `$defs.DeclarationKey` preimage `{package, node}` (FR-120 "Identities"),
/// the same text `fsl_semantics::model::key::declaration_identity_text`
/// gives, which checked clauses lower operation labels to.
pub(crate) fn declaration_enc(key: &DeclarationKey) -> Enc {
    Enc::Object(
        declaration_members(DeclarationRecord::of_key(key))
            .into_iter()
            .map(|(name, value)| (name, Enc::text(value)))
            .collect(),
    )
}

/// The declaration identity text of `key`.
pub(super) fn declaration_text(key: &DeclarationKey, limits: Limits) -> Result<String, Error> {
    DeclarationRecord::of_key(key).text(limits)
}

/// The same original declaration ordering projection, using the actual
/// native caller's admission and explicit identity/cancellation authority.
pub(super) fn declaration_text_with_budget(
    key: &DeclarationKey,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    budget: &mut dyn super::ModelKeyBudget,
    cancel: &filament_exact::Cancel,
) -> Result<String, super::ModelKeyError> {
    bounded::declaration_text(
        DeclarationRecord::of_key(key),
        identity,
        &mut SingleOwnerRunBudget::new(budget),
        cancel,
    )
}

pub(super) fn node_declaration_text(key: &NodeKey) -> Option<String> {
    DeclarationRecord::of_node(key)?
        .text(Limits::new(super::identity_limits().input_bytes))
        .ok()
}

/// FR-181's reference triple.
pub(crate) fn reference_enc(reference: &ObjectReference) -> Enc {
    projection::reference(reference)
}

pub(super) fn clock_place_enc(
    object: &ObjectReference,
    field: &DeclarationKey,
    path: &[PlaceStep],
    slots: &[usize],
) -> Enc {
    projection::clock_place(object, field, path, slots)
}

pub(super) fn clock_place_step_enc(step: &PlaceStep, slot: Option<usize>) -> Enc {
    projection::clock_place_step(step, slot)
}

/// FR-181's reference triple as RFC 8785 text: the encoding FR-196 names for
/// the `binding` member of a probability product key.
///
/// # Errors
///
/// [`Error`] when the reference is unencodable.
pub fn reference_canonical_text(reference: &ObjectReference) -> Result<String, Error> {
    reference_enc(reference).canonical_text(Limits::new(u64::MAX))
}

/// Emit the same FR-181 reference triple from borrowed identities.
/// All traversal and canonical storage is admitted by the supplied writer.
///
/// # Errors
///
/// The writer's byte, storage, allocation or encoding refusal.
pub fn encode_reference<S: Sink + ?Sized>(
    reference: &ObjectReference,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    projection::write_reference(reference, writer)
}

/// Write the existing declaration record directly through the caller's writer.
pub(crate) fn encode_declaration<S: Sink + ?Sized>(
    key: &DeclarationKey,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    projection::write_declaration(writer, DeclarationRecord::of_key(key))
}

/// The UnitId text: the RFC 8785 text of its structural identity record.
fn unit_enc(unit: &filament_exact::UnitId) -> Enc {
    identity_text(unit_identity_enc(unit), "a unit identity")
}

fn identity_text(value: Enc, what: &'static str) -> Enc {
    value
        .canonical_text(Limits::new(super::identity_limits().input_bytes))
        .map_or(Enc::Unencodable(what), Enc::text)
}

/// FR-088's UnitId identity record: `{declared: <NodeId>}` or the ordered
/// compound terms.
fn unit_identity_enc(unit: &filament_exact::UnitId) -> Enc {
    projection::unit_identity(unit)
}

/// A checked type node's producer declaration identity, `{package, node}`.
/// Type-environment keys are minted with the declaration's opaque producer
/// node as the final segment of their structural path.
#[cfg(test)]
fn declaration_name(key: &NodeKey) -> Enc {
    DeclarationRecord::of_node(key)
        .and_then(|record| {
            record
                .text(Limits::new(super::identity_limits().input_bytes))
                .ok()
        })
        .map_or(Enc::Unencodable("a declaration identity"), Enc::Str)
}

/// The first JSON value of `text` and the text after it.
fn take_json(text: &str) -> Option<(Json, &str)> {
    let mut values = serde_json::Deserializer::from_str(text).into_iter::<Json>();
    let value = values.next()?.ok()?;
    let rest = &text[values.byte_offset()..];
    Some((value, rest))
}

/// The effective identity [`write_effective`] wrote at the start of `text`,
/// and the text after it. Reads one record level per loop iteration and
/// refuses any other shape.
#[ix_trace_rs::string_edge]
fn take_effective(text: &str) -> Option<(EffectiveId, &str)> {
    let mut rest = text;
    let mut originals = Vec::new();
    loop {
        rest = rest.strip_prefix(r#"{"original":"#)?;
        let (original, after) = take_json(rest)?;
        let members = original.as_object()?;
        if members.len() != 2 {
            return None;
        }
        originals.push(OriginalDeclarationKey::new(
            members.get("package")?.as_str()?,
            members.get("node")?.as_str()?,
        ));
        rest = after.strip_prefix(r#","owner_effective_type":"#)?;
        if let Some(after_null) = rest.strip_prefix("null") {
            rest = after_null;
            break;
        }
    }
    for _ in &originals {
        rest = rest.strip_prefix('}')?;
    }
    let mut id = None;
    for original in originals.into_iter().rev() {
        id = Some(EffectiveId::new(id, original));
    }
    Some((id?, rest))
}

/// The reference [`reference_enc`] wrote at the start of `text`, and the
/// text after it: its canonical text names the members in sorted order, so
/// the text is matched member by member.
#[ix_trace_rs::string_edge]
fn take_reference(text: &str) -> Option<(ObjectReference, &str)> {
    let rest = text.strip_prefix(r#"{"identity":"#)?;
    let (identity, rest) = take_json(rest)?;
    let rest = rest.strip_prefix(r#","object_type":"#)?;
    let (object_type, rest) = take_effective(rest)?;
    let rest = rest.strip_prefix(r#","type":"reference","universe":"#)?;
    let (universe, rest) = take_json(rest)?;
    let rest = rest.strip_prefix('}')?;
    Some((
        ObjectReference::new(
            UniverseId::new(node_key_from_json(&universe).ok()?),
            object_type,
            filament_exact::ObjectId::new(identity.as_str()?).ok()?,
        ),
        rest,
    ))
}

/// Read the native reference text written by [`reference_canonical_text`].
/// Returns `None` for a malformed reference, universe or effective identity,
/// unknown members, or trailing input. This establishes structural identity,
/// not membership in any source model.
/// `#[string_edge]`: reads the canonical text this module's own encoder wrote.
#[ix_trace_rs::string_edge]
#[implements("FR-196-AC-15")]
pub fn parse_reference(text: &str) -> Option<ObjectReference> {
    match take_reference(text)? {
        (reference, "") => Some(reference),
        _ => None,
    }
}

/// A timed transition's `clock_place` argument split at the object it
/// names: the text before the object's reference, the reference, and the
/// text after it. `None` for any other text.
/// `#[string_edge]`: reads the canonical text this module's own encoder wrote.
#[ix_trace_rs::string_edge]
pub(super) fn split_clock_place(text: &str) -> Option<(&str, ObjectReference, &str)> {
    if !text.ends_with(r#","type":"clock_place"}"#) {
        return None;
    }
    let marker = r#","object":"#;
    let start = text.find(marker)? + marker.len();
    let (reference, after) = take_reference(&text[start..])?;
    Some((&text[..start], reference, after))
}

/// The reference a parameter's canonical text names: the text of a reference,
/// or of an option holding one. `Some(None)` is an absent option.
/// `#[string_edge]`: reads the canonical text this module's own encoder wrote.
#[ix_trace_rs::string_edge]
pub(super) fn parse_optional_reference(text: &str) -> Option<Option<ObjectReference>> {
    if let Some(inner) = text
        .strip_prefix(r#"{"type":"option","value":"#)
        .and_then(|rest| rest.strip_suffix('}'))
    {
        return if inner == "null" {
            Some(None)
        } else {
            parse_reference(inner).map(Some)
        };
    }
    parse_reference(text).map(Some)
}

/// The declarations a value's typed canonical form reads: the package's
/// record, tuple and union types and, where the caller has them, its
/// model variant types and source `enum` declarations.
#[derive(Clone, Copy)]
pub(crate) struct Typing<'t> {
    /// `None` only where a value is compared, not encoded: see
    /// [`values_equal`].
    types: Option<&'t TypeEnvironment>,
    variants: &'t [VariantTypeDeclaration],
    /// The unit's own `enum` declarations.
    enums: &'t [EnumBinding],
    /// The model enumerations a package route reads from its rows (FR-531),
    /// which a source route holds as `variants`.
    enum_members: Option<&'t filament_semantic_value::enumeration::EnumMemberIndex>,
    /// The element-count members of the pure-clock collections, which a
    /// record writes after its declared fields.
    clock_counts: &'t [super::ClockCount],
    /// The presence-bit members of the `Option<Clock>` fields, which a
    /// record writes as the field's option shell.
    clock_bits: &'t [(DeclarationKey, StateField)],
    /// The run's map-key names, when the caller keeps them.
    names: Option<&'t KeyNames>,
    /// Effective fields retained by the model system, including synthetic clock entries.
    state_fields: Option<&'t BTreeMap<DeclarationKey, std::sync::Arc<Vec<StateField>>>>,
    tuple_positions: Option<&'t BTreeMap<NodeKey, Vec<Option<usize>>>>,
}

/// The names a run's state keys write as map keys, each with the RFC 8785
/// bytes its map sorts by: every object reference and population name, built
/// once per run rather than once per key. A reference and a population name
/// are functions of the run's model alone.
#[derive(Default)]
pub(crate) struct KeyNames {
    references: RwLock<BTreeMap<DeclarationKey, BTreeMap<String, KeyName>>>,
    populations: Mutex<BTreeMap<DeclarationKey, KeyName>>,
}

/// A map key's RFC 8785 bytes and form.
pub(crate) type KeyName = (Vec<u8>, Enc);

/// A map key with the bytes [`map_enc`] orders it by.
pub(crate) fn keyed_name(key: Enc) -> KeyName {
    (
        Canonicalizer::default()
            .to_vec(&key, Limits::new(u64::MAX))
            .unwrap_or_default(),
        key,
    )
}

impl KeyNames {
    /// The reference of the object `key` of type `type_identity` as a map
    /// key; `None` when the reference does not resolve.
    fn reference(
        &self,
        model: &StateModel,
        type_identity: &DeclarationKey,
        key: &str,
    ) -> Option<KeyName> {
        if let Some(found) = self
            .references
            .read()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(type_identity)
            .and_then(|objects| objects.get(key))
        {
            return Some(found.clone());
        }
        let reference = model.object_reference(type_identity, key).ok()?;
        let named = keyed_name(reference_enc(&reference));
        self.references
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .entry(type_identity.clone())
            .or_default()
            .insert(key.to_owned(), named.clone());
        Some(named)
    }

    /// The population `population`'s name as a map key.
    fn population(&self, population: &DeclarationKey) -> KeyName {
        self.populations
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .entry(population.clone())
            .or_insert_with(|| keyed_name(population_name(population)))
            .clone()
    }
}

/// The map key a population's objects are written under.
fn population_name(population: &DeclarationKey) -> Enc {
    projection::population_name(population)
}

impl<'t> Typing<'t> {
    /// No declarations: a record, tuple or enum value has no form.
    pub(super) fn none() -> Self {
        Self {
            types: None,
            variants: &[],
            enums: &[],
            enum_members: None,
            clock_counts: &[],
            clock_bits: &[],
            names: None,
            state_fields: None,
            tuple_positions: None,
        }
    }

    /// The declared positions of a tuple type, when `key` names one.
    pub(crate) fn tuple_types(&self, key: &filament_exact::NodeKey) -> Option<&[ValueType]> {
        let declaration = self.types?.composite(key.clone())?;
        match declaration.shape() {
            filament_semantic_value::declaration::CompositeShape::Tuple(types) => Some(types),
            filament_semantic_value::declaration::CompositeShape::Record(_)
            | filament_semantic_value::declaration::CompositeShape::Union(_) => None,
        }
    }

    /// The record, tuple and union types of `types` and the variant types
    /// `variants`.
    pub(crate) fn with_variants(
        types: &'t TypeEnvironment,
        variants: &'t [VariantTypeDeclaration],
    ) -> Self {
        Self {
            types: Some(types),
            variants,
            enums: &[],
            enum_members: None,
            clock_counts: &[],
            clock_bits: &[],
            names: None,
            state_fields: None,
            tuple_positions: None,
        }
    }

    /// These declarations with the model enumerations `members`, when the
    /// caller reads them from a package's rows rather than declarations.
    pub(crate) fn with_enum_members(
        self,
        enum_members: Option<&'t filament_semantic_value::enumeration::EnumMemberIndex>,
    ) -> Self {
        Self {
            enum_members,
            ..self
        }
    }

    /// These declarations with the source `enum` declarations `enums`.
    pub(crate) fn with_enums(self, enums: &'t [EnumBinding]) -> Self {
        Self { enums, ..self }
    }

    /// These declarations with the element-count members `clock_counts`
    /// and the presence-bit members `clock_bits`.
    pub(crate) fn with_clock_members(
        self,
        clock_counts: &'t [super::ClockCount],
        clock_bits: &'t [(DeclarationKey, StateField)],
    ) -> Self {
        Self {
            clock_counts,
            clock_bits,
            ..self
        }
    }

    /// These declarations, writing the map-key names `names` keeps.
    pub(crate) fn with_names(self, names: &'t KeyNames) -> Self {
        Self {
            names: Some(names),
            ..self
        }
    }

    /// Borrow the model system's effective fields rather than constructing
    /// them again for each object's key.
    pub(crate) fn with_state_fields(
        self,
        fields: &'t BTreeMap<DeclarationKey, std::sync::Arc<Vec<StateField>>>,
    ) -> Self {
        Self {
            state_fields: Some(fields),
            ..self
        }
    }

    /// Authored tuple positions mapped to their data slots.
    pub(crate) fn with_tuple_positions(
        self,
        positions: &'t BTreeMap<NodeKey, Vec<Option<usize>>>,
    ) -> Self {
        Self {
            tuple_positions: Some(positions),
            ..self
        }
    }

    /// The present value of the record field or authored tuple position `name`.
    /// `value`; `None` when `value` is no record, the field is absent or
    /// its declaration is not in these types.
    #[ix_trace_rs::string_edge]
    pub(crate) fn component<'v>(&self, value: &'v Value, name: &str) -> Option<&'v Value> {
        let Value::Composite(composite) = value else {
            return None;
        };
        let shape = self
            .types?
            .composite(composite.declaration().clone())
            .map(CompositeDeclaration::shape)?;
        let position = match shape {
            CompositeShape::Record(fields) => {
                fields.iter().position(|field| field.name() == name)?
            }
            CompositeShape::Tuple(_) => {
                let authored = name.parse::<usize>().ok()?;
                match self
                    .tuple_positions
                    .and_then(|positions| positions.get(composite.declaration()))
                {
                    Some(positions) => positions.get(authored).copied().flatten()?,
                    None => authored,
                }
            }
            CompositeShape::Union(_) => return None,
        };
        match composite.slots().get(position)? {
            FieldValue::Present(value) => Some(value),
            FieldValue::Absent | FieldValue::Null => None,
        }
    }
}

/// FR-120's typed canonical form of `value`, its records, tuples, unions and
/// enums read from `typing`. A record value is
/// `{"type":"record","name":…,"fields":[{name, value}…]}` with `name` the
/// declaration identity text, one entry per declared field in
/// declaration order and an absent field `null`; a tuple is
/// `{"type":"tuple","name":…,"components":[…]}`; a union is
/// `{"type":"union","name":…,"member":…,"components":[…]}`; and an enum is
/// `{"type":"enum","name":…,"member":…}` with `name` the declaration identity
/// text of the model variant type or source `enum` and `member` the declared
/// case.
pub(crate) fn value_enc(value: &Value, typing: Typing<'_>) -> Enc {
    value_enc_with(value, typing, &|_| None)
}

/// A reference's replacement in a key-free encoding (FR-152): `Some` for a
/// reference the encoding names by a placeholder, `None` to encode it.
pub(super) type Placeholder<'p> = dyn Fn(&ObjectReference) -> Option<Enc> + 'p;
pub(super) type InitialOverrides = projection::InitialOverrides;
pub(super) type InitialRenaming = projection::InitialRenaming;

/// FR-181's typed canonical form of `value`, as [`value_enc`], with each
/// reference `placeholder` replaces written as its replacement, recursively
/// through options, collections, records, tuples and unions.
pub(super) fn value_enc_with(
    value: &Value,
    typing: Typing<'_>,
    placeholder: &Placeholder<'_>,
) -> Enc {
    value_enc_with_decimal_mode(value, typing, placeholder, false)
}

fn value_enc_with_decimal_mode(
    value: &Value,
    typing: Typing<'_>,
    placeholder: &Placeholder<'_>,
    normalize_decimal: bool,
) -> Enc {
    projection::value(value, typing, placeholder, normalize_decimal)
}

/// Whether two values have the same typed canonical form. A value with no
/// form equals nothing. Two records, tuples or unions are compared
/// component by component, which is what their forms compare: one
/// declaration, one member, and the same component at each slot. Two enum
/// members are compared by variant and rank, which is what an enum's form
/// names; options and collections, which may hold any of these, element by
/// element.
pub(super) fn values_equal(left: &Value, right: &Value) -> bool {
    values_equal_selected(left, right, None).expect("ordinary equality has no diagnostic admission")
}

pub(super) fn values_equal_selected(
    left: &Value,
    right: &Value,
    walk: Option<&super::walk::Walk<'_, '_>>,
) -> Result<bool, crate::simulation::ExpansionStop> {
    // The pairs still to compare: a mismatch anywhere decides, so the order
    // does not matter and the work list replaces one native frame per
    // nesting level.
    let mut pairs = Vec::new();
    equality_pairs_room(walk, &mut pairs, 1)?;
    pairs.push((left, right));
    while let Some((left, right)) = pairs.pop() {
        if let Some(walk) = walk {
            walk.prepare_native_values(&mut |admission| {
                let result = admission.work(1);
                result.ok_or_else(|| {
                    admission.stopped.take().unwrap_or_else(|| {
                        super::ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN))
                    })
                })
            })?;
        }
        match (left, right) {
            (Value::Composite(left), Value::Composite(right)) => {
                if !equality_nodes(walk, left.declaration(), right.declaration())?
                    || left.slots().len() != right.slots().len()
                {
                    return Ok(false);
                }
                for (left, right) in left.slots().iter().zip(right.slots()) {
                    match (left, right) {
                        (FieldValue::Present(left), FieldValue::Present(right)) => {
                            equality_pairs_room(walk, &mut pairs, 1)?;
                            pairs.push((left, right));
                        }
                        (
                            FieldValue::Absent | FieldValue::Null,
                            FieldValue::Absent | FieldValue::Null,
                        ) => {}
                        _ => return Ok(false),
                    }
                }
            }
            (Value::Union(left), Value::Union(right)) => {
                if !equality_nodes(walk, left.declaration(), right.declaration())?
                    || !equality_text(
                        walk,
                        left.member().identifier(),
                        right.member().identifier(),
                    )?
                    || left.payload().len() != right.payload().len()
                {
                    return Ok(false);
                }
                equality_pairs_room(walk, &mut pairs, left.payload().len())?;
                pairs.extend(left.payload().iter().zip(right.payload()));
            }
            (Value::Enum(left), Value::Enum(right)) => {
                if let Some(walk) = walk {
                    walk.prepare_native_values(&mut |admission| {
                        let ready = admission.enum_member_comparison_work(left, right);
                        admission.required(ready)
                    })?;
                }
                if left != right {
                    return Ok(false);
                }
            }
            (Value::Option(left), Value::Option(right)) => {
                if let Some(walk) = walk {
                    walk.prepare_native_values(&mut |admission| {
                        let ready = admission
                            .type_comparison_work(left.payload_type(), right.payload_type());
                        admission.required(ready)
                    })?;
                }
                if left.payload_type() != right.payload_type() {
                    return Ok(false);
                }
                match (left.payload(), right.payload()) {
                    (Some(left), Some(right)) => {
                        equality_pairs_room(walk, &mut pairs, 1)?;
                        pairs.push((left, right));
                    }
                    (None, None) => {}
                    _ => return Ok(false),
                }
            }
            (Value::Collection(left), Value::Collection(right)) => {
                if let Some(walk) = walk {
                    walk.prepare_native_values(&mut |admission| {
                        let ready = admission.collection_type_comparison_work(
                            left.collection_type(),
                            right.collection_type(),
                        );
                        admission.required(ready)
                    })?;
                }
                if left.collection_type() != right.collection_type()
                    || left.elements().len() != right.elements().len()
                {
                    return Ok(false);
                }
                equality_pairs_room(walk, &mut pairs, left.elements().len())?;
                pairs.extend(left.elements().iter().zip(right.elements()));
            }
            (
                Value::Composite(_)
                | Value::Union(_)
                | Value::Enum(_)
                | Value::Option(_)
                | Value::Collection(_),
                _,
            )
            | (
                _,
                Value::Composite(_)
                | Value::Union(_)
                | Value::Enum(_)
                | Value::Option(_)
                | Value::Collection(_),
            ) => return Ok(false),
            _ => {
                let equal = match walk {
                    Some(walk) => projection::with_untyped_value(left, walk, |left| {
                        projection::with_untyped_value(right, walk, |right| {
                            if matches!(
                                (left, right),
                                (Enc::Unencodable(_), _) | (_, Enc::Unencodable(_))
                            ) {
                                Ok(false)
                            } else {
                                Ok(left.cmp_selected(right, Some(walk))?.is_eq())
                            }
                        })
                    })?,
                    None => {
                        let (left, right) = (untyped_value_enc(left), untyped_value_enc(right));
                        !matches!(
                            (&left, &right),
                            (Enc::Unencodable(_), _) | (_, Enc::Unencodable(_))
                        ) && left == right
                    }
                };
                if !equal {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

#[implements("FR-226-AC-13")]
pub(super) fn equality_work(
    walk: Option<&super::walk::Walk<'_, '_>>,
    units: u64,
) -> Result<(), crate::simulation::ExpansionStop> {
    if let Some(walk) = walk {
        walk.prepare_native_values(&mut |admission| {
            let result = admission.work(units);
            result.ok_or_else(|| {
                admission.stopped.take().unwrap_or_else(|| {
                    super::ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN))
                })
            })
        })?;
    }
    Ok(())
}

fn equality_size_work(
    walk: Option<&super::walk::Walk<'_, '_>>,
    units: usize,
) -> Result<(), crate::simulation::ExpansionStop> {
    if let Some(walk) = walk {
        walk.prepare_native_values(&mut |admission| {
            let units = u64::try_from(units).map_err(|_| super::ModelKeyError::SizeOverflow)?;
            let ready = admission.work(units);
            admission.required(ready)
        })?;
    }
    Ok(())
}

#[implements("FR-226-AC-13")]
pub(super) fn compare_bytes(
    walk: Option<&super::walk::Walk<'_, '_>>,
    left: &[u8],
    right: &[u8],
) -> Result<Ordering, crate::simulation::ExpansionStop> {
    let Some(walk) = walk else {
        return Ok(left.cmp(right));
    };
    walk.prepare_native_values(&mut |admission| {
        let (mut left, mut right) = (left.iter(), right.iter());
        loop {
            let result = admission.work(1);
            result.ok_or_else(|| {
                admission.stopped.take().unwrap_or_else(|| {
                    super::ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN))
                })
            })?;
            match (left.next(), right.next()) {
                (Some(left), Some(right)) => {
                    let order = left.cmp(right);
                    if !order.is_eq() {
                        return Ok(order);
                    }
                }
                (None, None) => return Ok(Ordering::Equal),
                (Some(_), None) => return Ok(Ordering::Greater),
                (None, Some(_)) => return Ok(Ordering::Less),
            }
        }
    })
}

fn compare_nodes(
    walk: Option<&super::walk::Walk<'_, '_>>,
    left: &NodeKey,
    right: &NodeKey,
) -> Result<Ordering, crate::simulation::ExpansionStop> {
    let Some(walk) = walk else {
        return Ok(left.cmp(right));
    };
    walk.prepare_native_values(&mut |admission| {
        let order = admission.node_order(left, right);
        admission.required(order)
    })
}

fn equality_nodes(
    walk: Option<&super::walk::Walk<'_, '_>>,
    left: &NodeKey,
    right: &NodeKey,
) -> Result<bool, crate::simulation::ExpansionStop> {
    match walk {
        Some(walk) => walk.prepare_native_values(&mut |admission| {
            let result = admission.nodes_equal(left, right);
            result.ok_or_else(|| {
                admission.stopped.take().unwrap_or_else(|| {
                    super::ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN))
                })
            })
        }),
        None => Ok(left == right),
    }
}

fn equality_text(
    walk: Option<&super::walk::Walk<'_, '_>>,
    left: &str,
    right: &str,
) -> Result<bool, crate::simulation::ExpansionStop> {
    if let Some(walk) = walk {
        walk.prepare_native_values(&mut |admission| {
            let ready = admission.text_comparison_work(left, right);
            admission.required(ready)
        })?;
    }
    Ok(left == right)
}

fn equality_pairs_room<T>(
    walk: Option<&super::walk::Walk<'_, '_>>,
    pairs: &mut Vec<T>,
    additional: usize,
) -> Result<(), crate::simulation::ExpansionStop> {
    if let Some(walk) = walk {
        walk.prepare_native_values(&mut |admission| {
            let result = admission.room(pairs, additional);
            result.ok_or_else(|| {
                admission.stopped.take().unwrap_or_else(|| {
                    super::ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN))
                })
            })
        })?;
    }
    Ok(())
}

/// A value's typed canonical form where no package declarations are at
/// hand: every family but records, tuples and enums, which have none here.
pub(crate) fn untyped_value_enc(value: &Value) -> Enc {
    value_enc(value, Typing::none())
}

/// A value's FR-181 typed canonical form as JSON, where no package
/// declarations are at hand (a record, tuple or enum has none here).
///
/// `None` when the value is unencodable.
pub fn value_json(value: &Value) -> Option<serde_json::Value> {
    canonical_json(&untyped_value_enc(value))
}

/// A value's FR-181 typed canonical form as JSON, its records, tuples,
/// unions and enums read from `types`, `variants` and `enums`.
///
/// `None` when the value is unencodable.
#[implements("FR-120-AC-16")]
pub fn typed_value_json(
    value: &Value,
    types: &TypeEnvironment,
    variants: &[VariantTypeDeclaration],
    enums: &[EnumBinding],
) -> Option<serde_json::Value> {
    canonical_json(&value_enc(
        value,
        Typing::with_variants(types, variants).with_enums(enums),
    ))
}

/// A typed value with both model variants and an authenticated enum index.
/// `None` when the value has no canonical form in those declarations.
pub fn typed_value_json_with_enum_members(
    value: &Value,
    types: &TypeEnvironment,
    variants: &[VariantTypeDeclaration],
    enum_members: &filament_semantic_value::enumeration::EnumMemberIndex,
) -> Option<serde_json::Value> {
    canonical_json(&value_enc(
        value,
        Typing::with_variants(types, variants).with_enum_members(Some(enum_members)),
    ))
}

/// A typed value with enum identities read from an admitted package.
#[implements("FR-120-AC-16")]
pub fn package_value_json(
    value: &Value,
    types: &TypeEnvironment,
    enum_members: &filament_semantic_value::enumeration::EnumMemberIndex,
) -> Option<serde_json::Value> {
    typed_value_json_with_enum_members(value, types, &[], enum_members)
}

/// The immutable type and identity inputs that determine a run value's bytes.
pub struct RunValueContext<'a> {
    types: &'a TypeEnvironment,
    enums: &'a [EnumBinding],
    variants: &'a [VariantTypeDeclaration],
    enum_members: Option<&'a filament_semantic_value::enumeration::EnumMemberIndex>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
}

impl<'a> RunValueContext<'a> {
    /// Build the typed and identity context for one borrowed run value.
    pub fn new(
        types: &'a TypeEnvironment,
        enums: &'a [EnumBinding],
        variants: &'a [VariantTypeDeclaration],
        enum_members: Option<&'a filament_semantic_value::enumeration::EnumMemberIndex>,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Self {
        Self {
            types,
            enums,
            variants,
            enum_members,
            identity,
        }
    }
}

/// Write one borrowed value using the supplied typed and identity context.
///
/// The context groups the declarations and identity limit that determine the
/// canonical value bytes. The budget and cancellation token remain operation
/// inputs because they govern this individual write.
///
/// # Errors
/// The original caller work/storage/cancellation refusal, a physical
/// allocation failure, or an unencodable admitted value.
///
/// Every visit, identity copy, decimal conversion and buffer reservation is
/// admitted before work. No retained encoding tree is constructed first.
pub fn run_value_bytes(
    value: &Value,
    context: RunValueContext<'_>,
    budget: &mut dyn RunValueBudget,
    cancel: &filament_exact::Cancel,
) -> Result<Vec<u8>, super::ModelKeyError> {
    let RunValueContext {
        types,
        enums,
        variants,
        enum_members,
        identity,
    } = context;
    bounded::value_bytes(
        value,
        Typing::with_variants(types, variants)
            .with_enums(enums)
            .with_enum_members(enum_members),
        identity,
        budget,
        cancel,
    )
}

/// Resource ownership for a borrowed typed result. A reference's owning
/// declaration is selected before its identity is inspected or copied.
pub trait RunValueBudget: super::ModelKeyBudget {
    /// Enter the actual reference declaration's resource owner.
    fn begin_reference(&mut self, reference: &ObjectReference) -> Result<(), super::ModelKeyError>;
    /// Restore the prior owner after success or failure; this performs no work.
    fn end_reference(&mut self);
}

/// A result whose existing caller budget already owns every reference.
pub struct SingleOwnerRunBudget<'a>(&'a mut dyn super::ModelKeyBudget);

impl<'a> SingleOwnerRunBudget<'a> {
    /// Borrow the genuine caller budget without creating an allowance.
    pub fn new(budget: &'a mut dyn super::ModelKeyBudget) -> Self {
        Self(budget)
    }
}

impl filament_exact::Reservation for SingleOwnerRunBudget<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.0.reserve(bytes)
    }
}
impl filament_exact::IntegerDecimalBudget for SingleOwnerRunBudget<'_> {
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.0.work(units)
    }
}
impl super::ModelKeyBudget for SingleOwnerRunBudget<'_> {
    #[implements("FR-226-AC-13")]
    fn preserve_key_failure(&mut self, original: super::ModelKeyError) -> super::ModelKeyError {
        self.0.preserve_key_failure(original)
    }

    #[implements("FR-226-AC-13")]
    fn permit_key_allocation(
        &mut self,
        requested: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        self.0.permit_key_allocation(requested)
    }

    #[implements("FR-226-AC-13")]
    fn initialize_key_storage(
        &mut self,
        initialized_bytes: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        self.0.initialize_key_storage(initialized_bytes)
    }

    fn integer(
        &mut self,
        value: &filament_exact::Integer,
    ) -> Result<(), filament_exact::ReservationDenied> {
        self.0.integer(value)
    }
}
impl RunValueBudget for SingleOwnerRunBudget<'_> {
    fn begin_reference(&mut self, _: &ObjectReference) -> Result<(), super::ModelKeyError> {
        // The caller's established single owner remains selected.
        Ok(())
    }
    fn end_reference(&mut self) {}
}

/// The canonical declaration name of an admitted run type's structural key.
pub fn run_declaration_name(key: &NodeKey) -> Option<String> {
    DeclarationRecord::of_node(key)?
        .text(Limits::new(u64::MAX))
        .ok()
}

/// `value` through the one canonical writer, read back as JSON.
///
/// `None` when the value is unencodable.
pub fn canonical_json<T: filament_canonical::Encode + ?Sized>(
    value: &T,
) -> Option<serde_json::Value> {
    let bytes = filament_canonical::to_vec(value, Limits::new(u64::MAX)).ok()?;
    serde_json::from_slice(&bytes).ok()
}

/// FR-181's `map`: `{"type":"map","entries":[{"key":..,"value":..}, ...]}`
/// with the entries ascending by the key's RFC 8785 bytes.
pub(crate) fn map_enc(entries: Vec<(Enc, Enc)>) -> Enc {
    Enc::Map(entries)
}

/// [`map_enc`] of entries that carry their key's RFC 8785 bytes, so a caller
/// that writes one key in many maps encodes it once.
pub(crate) fn sorted_map_enc(mut keyed: Vec<(Vec<u8>, Enc, Enc)>) -> Enc {
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    projection::sorted_map(keyed)
}

/// The `semantic` member of a model state's key (FR-120 "State, state key
/// and anchor"): each population's declaration identity text, mapped to its
/// objects' reference triples, each mapped to a `record` of its declared
/// fields in declaration order. A state that lists relationship extents adds
/// one more entry, keyed by the text `relationships` (no population key is
/// text of that form), mapping each listed relationship's identity text to
/// its completeness and its instance pairs in ascending canonical order, so
/// two states differing only in their extents have different keys.
pub(crate) fn semantic_enc(model: &StateModel, state: &ModelState, typing: Typing<'_>) -> Enc {
    projection::semantic(model, state, typing)
}

/// One object's `record` in a state key (FR-120): its type name and its
/// declared fields in declaration order, each reference `placeholder`
/// replaces written as its replacement.
pub(super) fn object_enc(
    model: &StateModel,
    object: &fsl_semantics::model::state::StateObject,
    typing: Typing<'_>,
    placeholder: &Placeholder<'_>,
) -> Enc {
    projection::object(model, object, typing, placeholder)
}

#[implements("FR-120-AC-37", "FR-126-AC-26")]
pub(super) fn initial_object_enc(
    model: &StateModel,
    object: &fsl_semantics::model::state::StateObject,
    identity: (&DeclarationKey, &str),
    typing: Typing<'_>,
    placeholder: &Placeholder<'_>,
    overrides: &InitialOverrides,
    renaming: &InitialRenaming,
) -> Enc {
    projection::initial_object(
        model,
        object,
        identity,
        typing,
        placeholder,
        overrides,
        renaming,
    )
}

/// A declaration's identity text, or `None` when it has no canonical
/// encoding.
pub fn declaration_identity_text(key: &DeclarationKey) -> Option<String> {
    declaration_text(key, Limits::new(u64::MAX)).ok()
}

/// FR-181's state key for a model state (FR-120 "State, state key and
/// anchor"): the unused members are empty maps.
#[implements("FR-120-AC-4")]
pub(super) fn model_key(model: &StateModel, state: &ModelState, typing: Typing<'_>) -> ModelKey {
    ModelKey(
        ModelKeyValue::Tree(model_key_tree(model, state, typing)),
        #[cfg(feature = "engine-probe")]
        None,
    )
}

#[implements("FR-120-AC-4")]
pub(super) fn model_key_tree(model: &StateModel, state: &ModelState, typing: Typing<'_>) -> Enc {
    projection::model_state(model, state, typing)
}

#[implements("FR-120-AC-4")]
pub(super) fn initial_model_key(
    model: &StateModel,
    state: &ModelState,
    typing: Typing<'_>,
    overrides: &InitialOverrides,
    renaming: &InitialRenaming,
) -> ModelKey {
    ModelKey(
        ModelKeyValue::Tree(projection::initial_model_state(
            model, state, typing, overrides, renaming,
        )),
        #[cfg(feature = "engine-probe")]
        None,
    )
}

#[cfg(test)]
mod tests {
    use filament_exact::{
        from_admitted, CollectionKind, CollectionType, Integer, Quantity, Rational, Timestamp,
        UnitId, Uuid, ValueType,
    };
    use ix_trace_rs::trace;

    use super::*;

    #[trace("FR-120-AC-4")]
    #[test]
    fn a_supplied_model_key_document_keeps_its_members_and_byte_boundary() {
        let bytes = br#"{"state":{"name":"a\\b"},"type":"simulation-state"}"#;
        let document = Arc::new(
            filament_canonical::read(bytes, bytes.len() as u64).expect("literal canonical key"),
        );
        let key = ModelKey::from_canonical_document(Arc::clone(&document));
        let ModelKeyValue::Canonical(retained) = &key.0 else {
            panic!("the supplied document remains the storage owner");
        };
        assert!(Arc::ptr_eq(retained, &document));
        assert_eq!(
            filament_canonical::to_vec(&key, Limits::new(bytes.len() as u64)).unwrap(),
            bytes,
        );
        assert!(filament_canonical::to_vec(&key, Limits::new(bytes.len() as u64 - 1)).is_err());
    }

    fn value_enc(value: &Value, typing: Typing<'_>) -> Enc {
        let retained = super::value_enc(value, typing);
        let legacy = retained.canonical_text(Limits::new(1 << 20));
        let admitted = super::bounded::value_for_test(value, typing);
        match (legacy, admitted) {
            (Ok(expected), Ok(bytes)) => assert_eq!(
                bytes,
                expected.as_bytes(),
                "bounded value projection must satisfy the same literal oracle"
            ),
            (Err(_), Err(super::super::ModelKeyError::Unsupported(_))) => {}
            (legacy, admitted) => {
                panic!("legacy/bounded refusal mismatch: {legacy:?} / {admitted:?}")
            }
        }
        retained
    }

    /// FR-181's integer form is an exact decimal string.
    #[trace("TC-471", "FR-120-AC-4")]
    #[test]
    fn an_integer_encodes_as_a_tagged_decimal_string() {
        let text = untyped_value_enc(&Value::Integer(Integer::from(-12_i64)))
            .canonical_text(Limits::new(1024))
            .expect("an integer encodes");
        assert_eq!(text, r#"{"type":"integer","value":"-12"}"#);
    }

    /// FR-181-AC-19: UUID and Timestamp use their distinct typed forms.
    #[trace("TC-1195", "FR-120-AC-16")]
    #[test]
    fn uuid_and_timestamp_encode_in_their_typed_forms() {
        let uuid = Uuid::from_canonical_text("00112233-4455-6677-8899-aabbccddeeff")
            .expect("canonical UUID");
        let timestamp = Timestamp::from_canonical_text("-1").expect("canonical timestamp");
        let typing = Typing::none();

        assert_eq!(
            value_enc(&Value::Uuid(uuid), typing)
                .canonical_text(Limits::new(1024))
                .expect("a UUID encodes"),
            r#"{"type":"uuid","value":"00112233-4455-6677-8899-aabbccddeeff"}"#
        );
        assert_eq!(
            value_enc(&Value::Timestamp(timestamp), typing)
                .canonical_text(Limits::new(1024))
                .expect("a Timestamp encodes"),
            r#"{"nanoseconds":"-1","type":"timestamp"}"#
        );
    }

    /// FR-181-AC-19/20: UUID and Timestamp set members use their typed forms
    /// and sets order those forms by their encoded JCS bytes.
    #[trace("TC-1195", "FR-120-AC-17")]
    #[test]
    fn uuid_and_timestamp_sets_encode_in_canonical_byte_order() {
        let uuid = |value| Value::Uuid(Uuid::from_canonical_text(value).expect("canonical UUID"));
        let timestamp = |value| {
            Value::Timestamp(Timestamp::from_canonical_text(value).expect("canonical timestamp"))
        };
        let ids = from_admitted(
            CollectionType::new(CollectionKind::Set, ValueType::Uuid, None),
            vec![
                uuid("00112233-4455-6677-8899-aabbccddeeff"),
                uuid("00112233-4455-6677-8899-aabbccddeefe"),
            ],
        );
        let times = from_admitted(
            CollectionType::new(CollectionKind::Set, ValueType::Timestamp, None),
            vec![timestamp("2"), timestamp("10")],
        );
        let typing = Typing::none();

        assert_eq!(
            value_enc(&ids, typing)
                .canonical_text(Limits::new(1024))
                .expect("the UUID set encodes"),
            r#"{"elements":[{"type":"uuid","value":"00112233-4455-6677-8899-aabbccddeefe"},{"type":"uuid","value":"00112233-4455-6677-8899-aabbccddeeff"}],"type":"set"}"#
        );
        assert_eq!(
            value_enc(&times, typing)
                .canonical_text(Limits::new(1024))
                .expect("the Timestamp set encodes"),
            r#"{"elements":[{"nanoseconds":"10","type":"timestamp"},{"nanoseconds":"2","type":"timestamp"}],"type":"set"}"#
        );
    }

    /// FR-120: a unit identity is written as its UnitId text.
    #[test]
    fn a_unit_encodes_as_its_identity_text() {
        let unit = UnitId::compound(vec![
            (crate::test_ids::node_key([1]), Integer::from(1_i64)),
            (crate::test_ids::node_key([2]), Integer::from(-2_i64)),
        ]);
        let text = Enc::Object(vec![("unit", unit_enc(&unit))])
            .canonical_text(Limits::new(1024))
            .expect("a unit encodes");
        let identity_text = unit_identity_enc(&unit)
            .canonical_text(Limits::new(1024))
            .expect("the UnitId identity has canonical text");
        assert_eq!(
            text,
            format!(
                r#"{{"unit":{}}}"#,
                serde_json::to_string(&identity_text).expect("unit text serializes")
            )
        );
    }

    fn declaration_json(seed: u8) -> String {
        serde_json::to_string(&format!(r#"{{"node":"[{seed}]","package":"fixture"}}"#))
            .expect("DeclarationKey identity text is a JSON string")
    }

    #[test]
    fn a_type_node_name_is_the_declaration_key_identity_text() {
        assert_eq!(
            declaration_name(&crate::test_ids::node_key([0x11]))
                .canonical_text(Limits::new(1024))
                .expect("a declaration name encodes"),
            declaration_json(0x11)
        );
    }

    /// An effective identity owned through `depth` declarations.
    fn owned_chain(depth: usize) -> EffectiveId {
        let mut id = None;
        for level in 0..=depth {
            id = Some(EffectiveId::new(
                id,
                OriginalDeclarationKey::new("fixture", format!("Level{level}")),
            ));
        }
        id.expect("a chain has a root")
    }

    /// FR-201: a deep owner chain writes and reads back one loop iteration per
    /// level, and the reference it travels in round-trips.
    #[test]
    fn a_deep_owner_chain_round_trips_through_a_reference() {
        let reference = ObjectReference::new(
            crate::test_ids::universe_id([1]),
            owned_chain(5000),
            filament_exact::ObjectId::new("object").expect("an object identity"),
        );
        let text = reference_enc(&reference)
            .canonical_text(Limits::new(u64::MAX))
            .expect("the reference encodes");
        assert_eq!(parse_reference(&text), Some(reference));
    }

    #[trace("FR-196-AC-6", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[test]
    fn borrowed_reference_encoding_preserves_the_owner_schema() {
        let reference = ObjectReference::new(
            crate::test_ids::universe_id([1]),
            owned_chain(2),
            filament_exact::ObjectId::new("object").unwrap(),
        );
        struct Borrowed<'a>(&'a ObjectReference);
        impl Encode for Borrowed<'_> {
            fn encode_into<S: Sink + ?Sized>(
                &self,
                writer: &mut Writer<'_, S>,
            ) -> Result<(), Error> {
                encode_reference(self.0, writer)
            }
        }
        let expected = reference_canonical_text(&reference).unwrap();
        assert_eq!(
            filament_canonical::to_vec(&Borrowed(&reference), Limits::new(expected.len() as u64))
                .unwrap(),
            expected.as_bytes()
        );
        assert!(matches!(
            filament_canonical::to_vec(
                &Borrowed(&reference),
                Limits::new(expected.len() as u64 - 1)
            ),
            Err(Error::Limit(_))
        ));
    }

    /// The reference object streams in RFC 8785 member order: the in-order
    /// writer refuses any other order, and the bytes equal the sorted text.
    #[trace("FR-196-AC-6", "FR-201-AC-9")]
    #[test]
    fn borrowed_reference_encoding_is_in_rfc_8785_order() {
        struct Unmetered;
        impl filament_canonical::Reservation for Unmetered {
            fn reserve(
                &mut self,
                _bytes: usize,
            ) -> Result<(), filament_canonical::ReservationDenied> {
                Ok(())
            }
        }
        struct Borrowed<'a>(&'a ObjectReference);
        impl Encode for Borrowed<'_> {
            fn encode_into<S: Sink + ?Sized>(
                &self,
                writer: &mut Writer<'_, S>,
            ) -> Result<(), Error> {
                // As the on-each activation key does: the reference is a member of an array.
                writer.begin_array()?;
                encode_reference(self.0, writer)?;
                writer.end_array()
            }
        }
        let reference = ObjectReference::new(
            crate::test_ids::universe_id([1]),
            owned_chain(2),
            filament_exact::ObjectId::new("object").unwrap(),
        );
        let mut streamed = Vec::new();
        filament_canonical::encode_in_order_with_reservation(
            &mut streamed,
            &Borrowed(&reference),
            Limits::new(u64::MAX),
            &mut Unmetered,
        )
        .expect("members arrive in RFC 8785 order");
        assert_eq!(
            streamed,
            format!("[{}]", reference_canonical_text(&reference).unwrap()).as_bytes()
        );
    }

    /// FR-201: a reference text whose effective identity is malformed has no
    /// reading.
    #[test]
    fn a_malformed_effective_identity_is_refused() {
        let reference = ObjectReference::new(
            crate::test_ids::universe_id([1]),
            owned_chain(2),
            filament_exact::ObjectId::new("object").expect("an object identity"),
        );
        let text = reference_enc(&reference)
            .canonical_text(Limits::new(1 << 20))
            .expect("the reference encodes");
        // One closing brace short, an extra member, and a foreign shape.
        let short = text.replacen("null}}}", "null}}", 1);
        assert!(parse_reference(&short).is_none());
        let extra = text.replacen(r#"{"node":"#, r#"{"extra":1,"node":"#, 1);
        assert!(parse_reference(&extra).is_none());
        assert!(parse_reference(r#"{"identity":"o","object_type":7}"#).is_none());
    }

    /// The declarations of FR-120-AC-16's `Tag { sku: Integer, note?:
    /// Boolean }` (node `11…`), `Pair(Boolean, Integer)` (`22…`) and `Shape`
    /// with the nullary member `none` and the member `tagged(Tag)` (`33…`),
    /// and the values `Tag { sku }`, `Pair(true, -3)` and `none`.
    pub(super) fn declared() -> (TypeEnvironment, impl Fn(i64) -> Value, Value, Value) {
        use filament_exact::{from_admitted_slots, Presence, UnionMember, UnionValue};
        use filament_semantic_value::declaration::{
            CompositeDeclaration, FieldDeclaration, UnionMemberDeclaration,
        };
        let (tag, pair, shape) = (
            crate::test_ids::node_key([0x11]),
            crate::test_ids::node_key([0x22]),
            crate::test_ids::node_key([0x33]),
        );
        let none = UnionMember::from_admitted(shape.clone(), "none").expect("a member name");
        let types = TypeEnvironment::new(
            [
                CompositeDeclaration::new(
                    tag.clone(),
                    "Tag",
                    CompositeShape::Record(vec![
                        FieldDeclaration::new("sku", ValueType::Integer, Presence::Required),
                        FieldDeclaration::new("note", ValueType::Boolean, Presence::Optional),
                    ]),
                ),
                CompositeDeclaration::new(
                    pair.clone(),
                    "Pair",
                    CompositeShape::Tuple(vec![ValueType::Boolean, ValueType::Integer]),
                ),
                CompositeDeclaration::new(
                    shape.clone(),
                    "Shape",
                    CompositeShape::Union(vec![UnionMemberDeclaration::from_verified(
                        none.clone(),
                        vec![],
                    )]),
                ),
            ],
            [],
        )
        .expect("the declarations admit");
        let tag_value = move |sku: i64| {
            from_admitted_slots(
                tag.clone(),
                vec![
                    FieldValue::Present(Value::Integer(Integer::from(sku))),
                    FieldValue::Absent,
                ]
                .into_boxed_slice(),
            )
        };
        let pair_value = from_admitted_slots(
            pair,
            vec![
                FieldValue::Present(Value::Boolean(true)),
                FieldValue::Present(Value::Integer(Integer::from(-3_i64))),
            ]
            .into_boxed_slice(),
        );
        let none_value = UnionValue::from_admitted(none, vec![]);
        (types, tag_value, pair_value, none_value)
    }

    /// FR-120-AC-16 (TC-1195): declaration names use JCS DeclarationKey text.
    #[trace("TC-1195", "FR-120-AC-16")]
    #[test]
    fn a_record_tuple_and_union_encode_in_their_declared_forms() {
        let (types, tag, pair, none) = declared();
        let text = |value: &Value| {
            value_enc(value, Typing::with_variants(&types, &[]))
                .canonical_text(Limits::new(4096))
                .expect("the value encodes")
        };
        let (tag_name, pair_name, shape_name) = (
            declaration_json(0x11),
            declaration_json(0x22),
            declaration_json(0x33),
        );
        assert_eq!(
            text(&tag(7)),
            format!(
                r#"{{"fields":[{{"name":"sku","value":{{"type":"integer","value":"7"}}}},{{"name":"note","value":null}}],"name":{tag_name},"type":"record"}}"#
            )
        );
        assert_eq!(
            text(&pair),
            format!(
                r#"{{"components":[{{"type":"boolean","value":true}},{{"type":"integer","value":"-3"}}],"name":{pair_name},"type":"tuple"}}"#
            )
        );
        assert_eq!(
            text(&none),
            format!(r#"{{"components":[],"member":"none","name":{shape_name},"type":"union"}}"#)
        );
        // Without the declarations a record has no form; a union keeps its.
        assert!(matches!(untyped_value_enc(&tag(7)), Enc::Unencodable(_)));
    }

    /// FR-120-AC-16 (TC-1195): the declared forms nest through an option and
    /// a set, whose records are ordered by their encoded bytes; equality
    /// compares records component by component.
    #[trace("TC-1195")]
    #[test]
    fn declared_forms_nest_through_options_and_sets() {
        let (types, tag, _, _) = declared();
        let typing = Typing::with_variants(&types, &[]);
        let record = |sku: &str| {
            format!(
                r#"{{"fields":[{{"name":"sku","value":{{"type":"integer","value":"{sku}"}}}},{{"name":"note","value":null}}],"name":{},"type":"record"}}"#,
                declaration_json(0x11)
            )
        };
        let tag_type = ValueType::Composite(crate::test_ids::node_key([0x11]));
        let option = filament_exact::OptionValue::from_admitted(tag_type.clone(), Some(tag(7)));
        assert_eq!(
            value_enc(&option, typing)
                .canonical_text(Limits::new(4096))
                .expect("the option encodes"),
            format!(r#"{{"type":"option","value":{}}}"#, record("7"))
        );
        let set = from_admitted(
            CollectionType::new(CollectionKind::Set, tag_type.clone(), None),
            vec![tag(7), tag(10)],
        );
        assert_eq!(
            value_enc(&set, typing)
                .canonical_text(Limits::new(4096))
                .expect("the set encodes"),
            format!(
                r#"{{"elements":[{},{}],"type":"set"}}"#,
                record("10"),
                record("7")
            )
        );
        assert!(values_equal(&tag(7), &tag(7)));
        assert!(!values_equal(&tag(7), &tag(10)));
        // Options and collections of records, and enum members, compare
        // element by element and by variant and rank (SR-1646005).
        let other = filament_exact::OptionValue::from_admitted(tag_type.clone(), Some(tag(10)));
        assert!(values_equal(&option, &option.clone()));
        assert!(!values_equal(&option, &other));
        assert!(values_equal(&set, &set.clone()));
        let member = |rank| {
            Value::Enum(filament_exact::EnumMember::new(
                crate::test_ids::variant_id([0xfd]),
                rank,
            ))
        };
        assert!(values_equal(&member(0), &member(0)));
        assert!(!values_equal(&member(0), &member(1)));
    }

    /// FR-120-AC-16 / FR-189-AC-15: a quantity keeps its exact magnitude and
    /// declared unit identity in the rational wire form.
    #[trace("TC-1195", "FR-120-AC-16")]
    #[test]
    fn a_quantity_encodes_its_rational_magnitude_and_unit() {
        let unit = UnitId::declared(crate::test_ids::node_key([0xab]));
        let quantity = Value::Quantity(Quantity::new(
            Rational::new(Integer::from(3_i64), Integer::from(2_i64)).expect("nonzero"),
            unit.clone(),
        ));
        let text = value_enc(&quantity, Typing::none())
            .canonical_text(Limits::new(1024))
            .expect("a quantity encodes");
        assert_eq!(
            text,
            format!(
                r#"{{"denominator":"2","numerator":"3","type":"rational","unit":{}}}"#,
                serde_json::to_string(
                    &unit_identity_enc(&unit)
                        .canonical_text(Limits::new(1024))
                        .expect("unit identity text")
                )
                .expect("unit text serializes")
            )
        );
    }

    /// FR-120-AC-16/17 (TC-1195): a retained decimal keeps its representation,
    /// while set and bag elements use the normalized representation.
    #[trace("TC-1195", "FR-120-AC-16", "FR-120-AC-17")]
    #[test]
    fn decimal_values_keep_or_normalize_representation_by_context() {
        use filament_exact::{Decimal, Integer};

        let decimal = Value::Decimal(Decimal::new(Integer::from(150_i64), 2));
        let typing = Typing::none();
        let retained = value_enc(&decimal, typing)
            .canonical_text(Limits::new(1024))
            .expect("a decimal encodes");
        assert_eq!(
            retained,
            r#"{"coefficient":"150","scale":"2","type":"decimal"}"#
        );

        let decimal_type = ValueType::Decimal(
            filament_exact::DecimalType::new(
                Integer::from(0_i64),
                Integer::from(1000_i64),
                0,
                2,
                filament_exact::RoundingMode::Exact,
            )
            .expect("valid decimal type"),
        );
        for kind in [CollectionKind::Set, CollectionKind::Bag] {
            let collection = from_admitted(
                CollectionType::new(kind, decimal_type.clone(), None),
                vec![decimal.clone()],
            );
            let text = value_enc(&collection, typing)
                .canonical_text(Limits::new(1024))
                .expect("a decimal collection encodes");
            let type_name = match kind {
                CollectionKind::Set => "set",
                CollectionKind::Bag => "bag",
                _ => unreachable!(),
            };
            assert_eq!(
                text,
                format!(
                    r#"{{"elements":[{{"coefficient":"15","scale":"1","type":"decimal"}}],"type":"{type_name}"}}"#
                )
            );
        }

        let option_type = ValueType::option(decimal_type.clone());
        let option = filament_exact::OptionValue::from_admitted(decimal_type, Some(decimal));
        let nested = from_admitted(
            CollectionType::new(CollectionKind::Set, option_type, None),
            vec![option],
        );
        assert_eq!(
            value_enc(&nested, typing)
                .canonical_text(Limits::new(1024))
                .expect("a nested decimal set encodes"),
            r#"{"elements":[{"type":"option","value":{"coefficient":"15","scale":"1","type":"decimal"}}],"type":"set"}"#
        );
    }

    /// A value with no form refuses to write rather than writing a guess.
    #[trace("TC-471", "FR-120-AC-4")]
    #[test]
    fn a_value_without_a_form_refuses_to_encode() {
        let text = Enc::Unencodable("a union value").canonical_text(Limits::new(1024));
        assert!(matches!(text, Err(Error::Serialize(_))));
    }

    /// FR-120-AC-18 (TC-1195): a Population handle has no typed canonical form.
    #[trace("TC-1195", "FR-120-AC-18")]
    #[test]
    fn a_population_value_keeps_its_typed_refusal() {
        let value = Value::Population(filament_exact::PopulationId::new(
            crate::test_ids::node_key([1]),
        ));
        assert!(matches!(
            value_enc(&value, Typing::none()).canonical_text(Limits::new(1024)),
            Err(Error::Serialize(_))
        ));
    }

    /// FSpec FR-181: a field declared `Option<T>` is an option value, none
    /// `{"type":"option","value":null}` and some wrapping the encoded payload.
    #[trace("TC-471", "FR-120-AC-4")]
    #[test]
    fn an_option_value_encodes_as_an_option_object() {
        let int = ValueType::Int(
            filament_exact::IntegerInterval::new(Integer::from(0_i64), Integer::from(2_i64))
                .expect("nonempty"),
        );
        let none = filament_exact::OptionValue::none(int.clone());
        let some = filament_exact::OptionValue::from_admitted(
            int,
            Some(Value::Integer(Integer::from(1_i64))),
        );
        let text = |value: &Value| {
            untyped_value_enc(value)
                .canonical_text(Limits::new(1024))
                .expect("an option encodes")
        };
        assert_eq!(text(&none), r#"{"type":"option","value":null}"#);
        assert_eq!(
            text(&some),
            r#"{"type":"option","value":{"type":"integer","value":"1"}}"#
        );
    }

    /// The direct writer's result for `value` under a `bound`-byte limit,
    /// bytes or refusal, against `filament_canonical::to_vec`'s.
    fn assert_written_as_encoded(canonical: &Canonicalizer, value: &Enc, bound: u64) {
        let limits = Limits::new(bound);
        let written = canonical.to_vec(value, limits);
        let encoded = filament_canonical::to_vec(value, limits);
        assert_eq!(
            format!("{written:?}"),
            format!("{encoded:?}"),
            "{value:?} under {bound} bytes"
        );
    }

    /// FR-101-AC-2 and FR-101-AC-11: [`Canonicalizer`] writes the bytes and
    /// the refusals `filament-canonical` gives, at every byte bound, for strings
    /// that escape and that do not, member names held in any order or
    /// twice, maps whose keys or values do not encode, shared values, and
    /// node, effective and declaration identities.
    #[trace("TC-453", "FR-101-AC-2", "FR-101-AC-11")]
    #[test]
    fn the_direct_writer_writes_the_encoded_bytes_and_refusals() {
        let declaration = DeclarationKey {
            package: "test/sym".to_owned(),
            node: "ix://test/sym/counters".to_owned(),
        };
        let strings = [
            "",
            "plain",
            "quote \" and \\ backslash",
            "line\nfeed",
            "unit\u{1f}separator",
            "delete\u{7f}",
            "na\u{ef}ve \u{e9}t\u{e9}",
            "supplementary \u{1f600} plane",
        ];
        let mut trees: Vec<Enc> = strings.iter().map(|text| Enc::text(*text)).collect();
        trees.extend([
            Enc::Null,
            Enc::Bool(true),
            Enc::Array(vec![Enc::Bool(false), Enc::Null, Enc::text("x")]),
            Enc::Object(Vec::new()),
            Enc::Object(vec![("b", Enc::text("x")), ("a", Enc::text("y"))]),
            Enc::Object(vec![("a", Enc::text("x")), ("b", Enc::text("y"))]),
            Enc::Object(vec![
                ("\u{e9}", Enc::Null),
                ("\u{1f600}", Enc::Null),
                ("z", Enc::Null),
            ]),
            Enc::Object(vec![("a", Enc::Null), ("b", Enc::Null), ("a", Enc::Null)]),
            Enc::Object(vec![("b", Enc::Unencodable("a b")), ("a", Enc::text("y"))]),
            Enc::Object(vec![
                ("b", Enc::Object(vec![("d", Enc::Null), ("c", Enc::Null)])),
                (
                    "a",
                    Enc::Array(vec![Enc::Object(vec![("f", Enc::Null), ("e", Enc::Null)])]),
                ),
            ]),
            Enc::Map(Vec::new()),
            Enc::Map(vec![
                (Enc::text("b"), Enc::Null),
                (Enc::text("a"), Enc::text("q\"")),
                (Enc::text("b"), Enc::Bool(true)),
            ]),
            Enc::Map(vec![
                (Enc::text("a"), Enc::Null),
                (Enc::Unencodable("a key"), Enc::Null),
            ]),
            Enc::Map(vec![(Enc::text("a"), Enc::Unencodable("a value"))]),
            Enc::shared(Enc::Object(vec![("k", Enc::text("v")), ("j", Enc::Null)])),
            Enc::shared(Enc::Unencodable("a shared value")),
            Enc::Array(vec![Enc::shared(Enc::Unencodable("a shared value"))]),
            Enc::Node(crate::test_ids::node_key([7])),
            Enc::Effective(crate::test_ids::effective_id([8])),
            Enc::Declaration(declaration.clone()),
            Enc::Object(vec![
                ("node", Enc::Node(crate::test_ids::node_key([7]))),
                (
                    "effective",
                    Enc::Effective(crate::test_ids::effective_id([8])),
                ),
                ("declaration", Enc::Declaration(declaration)),
            ]),
            Enc::Unencodable("a value"),
        ]);
        // One canonicalizer across every tree and bound, so identities are
        // written from its caches after their first use.
        let canonical = Canonicalizer::default();
        for tree in &trees {
            let length = filament_canonical::to_vec(tree, Limits::new(u64::MAX))
                .map_or(64, |bytes| {
                    u64::try_from(bytes.len()).expect("a length fits u64")
                });
            for bound in (0..=length.saturating_add(1)).chain([u64::MAX]) {
                assert_written_as_encoded(&canonical, tree, bound);
            }
        }
    }

    /// FR-101-AC-11: an object written beside bytes the caller wrote is
    /// left to the caller's encoding whenever it has no encoding or exceeds
    /// the bound, and is otherwise the object's RFC 8785 bytes.
    #[trace("TC-453", "FR-101-AC-11")]
    #[test]
    fn an_object_beside_written_bytes_is_written_only_when_it_encodes_within_the_bound() {
        let canonical = Canonicalizer::default();
        let members = [
            ("type", Enc::text("state")),
            ("control", Enc::Map(Vec::new())),
        ];
        let memory = br#"{"a":null}"#;
        let expected =
            br#"{"control":{"entries":[],"type":"map"},"memory":{"a":null},"type":"state"}"#;
        let bound = u64::try_from(expected.len()).expect("a length fits u64");
        assert_eq!(
            canonical.object_with(&members, "memory", memory, Limits::new(bound)),
            Some(expected.to_vec())
        );
        assert_eq!(
            canonical.object_with(&members, "memory", memory, Limits::new(bound - 1)),
            None
        );
        assert_eq!(
            canonical.object_with(&members, "type", memory, Limits::new(u64::MAX)),
            None
        );
        let unencodable = [("type", Enc::Unencodable("a rest point"))];
        assert_eq!(
            canonical.object_with(&unencodable, "memory", memory, Limits::new(u64::MAX)),
            None
        );
    }

    /// A thread stack too small for any recursion per nesting level here.
    const SMALL_STACK: usize = 512 * 1024;
    /// Deep enough that one native frame per level overflows `SMALL_STACK`.
    const DEEP: usize = 200_000;

    fn on_small_stack(work: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(work)
            .expect("the thread starts")
            .join()
            .expect("the work does not overflow the stack");
    }

    /// `depth` arrays, each holding the one below, around `leaf`.
    fn nested_arrays(depth: usize, leaf: Enc) -> Enc {
        let mut tree = leaf;
        for _ in 0..depth {
            tree = Enc::Array(vec![tree]);
        }
        tree
    }

    /// Objects, shared values and maps nested around `leaf`, in turn.
    fn nested_mixed(depth: usize, leaf: Enc) -> Enc {
        let mut tree = leaf;
        for level in 0..depth {
            tree = match level % 3 {
                0 => Enc::Object(vec![("a", tree), ("b", Enc::Null)]),
                1 => Enc::Shared(Arc::new(SharedEnc {
                    value: tree,
                    bytes: None,
                })),
                _ => Enc::Map(vec![(Enc::text("k"), tree)]),
            };
        }
        tree
    }

    /// A deep tree clones, compares, orders, prints and writes on a small
    /// stack, and drops there too.
    #[test]
    fn a_deep_tree_clones_compares_and_prints_on_a_small_stack() {
        on_small_stack(|| {
            for build in [nested_arrays, nested_mixed] {
                let tree = build(DEEP, Enc::Null);
                let same = tree.clone();
                assert_eq!(tree, same);
                assert_eq!(tree.cmp(&same), Ordering::Equal);
                let other = build(DEEP, Enc::Bool(true));
                assert_ne!(tree, other);
                assert_eq!(tree.cmp(&other), Ordering::Less);
                assert_eq!(other.partial_cmp(&tree), Some(Ordering::Greater));
                let printed = format!("{tree:?}");
                assert!(printed.starts_with("Array([") || printed.starts_with("Shared(SharedEnc"));
                assert!(printed.contains("Null"));
            }
        });
    }

    /// An ordinary tree compares and prints as a derived implementation
    /// does: by variant, then component by component, a shorter list first.
    #[test]
    fn ordinary_trees_compare_clone_and_print_as_derived() {
        let shared = |value: Enc, bytes: Option<&[u8]>| {
            Enc::Shared(Arc::new(SharedEnc {
                value,
                bytes: bytes.map(<[u8]>::to_vec),
            }))
        };
        let ascending = [
            Enc::Null,
            Enc::Bool(false),
            Enc::Bool(true),
            Enc::text("a"),
            Enc::text("b"),
            Enc::Array(Vec::new()),
            Enc::Array(vec![Enc::Null]),
            Enc::Array(vec![Enc::Null, Enc::Null]),
            Enc::Array(vec![Enc::Bool(false)]),
            Enc::Node(crate::test_ids::node_key([1])),
            Enc::Effective(crate::test_ids::effective_id([1])),
            Enc::Object(Vec::new()),
            Enc::Object(vec![("a", Enc::Null)]),
            Enc::Object(vec![("a", Enc::Null), ("a", Enc::Null)]),
            Enc::Object(vec![("a", Enc::Bool(true))]),
            Enc::Object(vec![("b", Enc::Null)]),
            shared(Enc::Null, None),
            shared(Enc::Null, Some(b"n")),
            shared(Enc::Bool(false), None),
            Enc::Map(Vec::new()),
            Enc::Map(vec![(Enc::Null, Enc::Null)]),
            Enc::Map(vec![(Enc::Null, Enc::Bool(false))]),
            Enc::Map(vec![(Enc::Bool(false), Enc::Null)]),
            Enc::Unencodable("a"),
            Enc::Unencodable("b"),
        ];
        // Each group is ordered by `rank`, so ascending order is only
        // asserted between neighbours of one variant or of rising rank.
        for pair in ascending.windows(2) {
            let [lower, higher] = pair else {
                unreachable!()
            };
            if lower.rank() <= higher.rank() {
                assert_eq!(lower.cmp(higher), Ordering::Less, "{lower:?} < {higher:?}");
                assert_eq!(higher.cmp(lower), Ordering::Greater);
            }
        }
        for tree in &ascending {
            assert_eq!(tree.clone(), *tree);
            assert_eq!(tree.cmp(tree), Ordering::Equal);
        }
        assert_eq!(
            format!(
                "{:?}",
                Enc::Object(vec![
                    ("a", Enc::Array(vec![Enc::Null, Enc::Bool(true)])),
                    ("b", Enc::Map(vec![(Enc::text("k"), Enc::Null)])),
                ])
            ),
            r#"Object([("a", Array([Null, Bool(true)])), ("b", Map([(Str("k"), Null)]))])"#
        );
        assert_eq!(
            format!("{:?}", shared(Enc::Null, Some(b"n"))),
            "Shared(SharedEnc { value: Null, bytes: Some([110]) })"
        );
    }

    /// The direct writer writes a tree of any depth, on a small stack, and
    /// its bytes are the ones `filament-canonical` gives.
    #[test]
    fn the_direct_writer_writes_any_depth_as_the_encoder_does() {
        on_small_stack(|| {
            let canonical = Canonicalizer::default();
            let limits = Limits::new(u64::MAX);
            let deep = nested_arrays(DEEP, Enc::Null);
            let expected = format!("{}null{}", "[".repeat(DEEP), "]".repeat(DEEP));
            assert_eq!(
                canonical.written(&deep, limits),
                Some(expected.into_bytes())
            );
            let mixed = nested_mixed(DEEP, Enc::Null);
            let written = canonical
                .written(&mixed, limits)
                .expect("a mixed tree writes");
            assert_eq!(
                filament_canonical::to_vec(&mixed, limits).ok(),
                Some(written)
            );
        });
    }

    /// Values nested deep compare on a small stack, equal and different.
    #[test]
    fn deep_values_compare_on_a_small_stack() {
        on_small_stack(|| {
            let nest = |leaf: bool| {
                let mut value = Value::Boolean(leaf);
                for _ in 0..DEEP {
                    value =
                        filament_exact::OptionValue::from_admitted(ValueType::Boolean, Some(value));
                }
                value
            };
            assert!(values_equal(&nest(true), &nest(true)));
            assert!(!values_equal(&nest(true), &nest(false)));
        });
    }

    /// The text of a map as the previous recursive encoder wrote it: each
    /// key's bytes found on their own, the entries ascending by them, equal
    /// keys in the order held.
    fn reference_map_text(entries: &[(Enc, Enc)]) -> String {
        let mut keyed: Vec<(String, String)> = entries
            .iter()
            .map(|(key, value)| (reference_text(key), reference_text(value)))
            .collect();
        keyed.sort_by(|left, right| left.0.cmp(&right.0));
        let entries: Vec<String> = keyed
            .iter()
            .map(|(key, value)| format!(r#"{{"key":{key},"value":{value}}}"#))
            .collect();
        format!(r#"{{"entries":[{}],"type":"map"}}"#, entries.join(","))
    }

    /// The text of the maps, nulls and strings of a tree, by recursion.
    fn reference_text(value: &Enc) -> String {
        match value {
            Enc::Null => "null".to_owned(),
            Enc::Str(text) => format!("{text:?}"),
            Enc::Map(entries) => reference_map_text(entries),
            _ => unreachable!("the reference covers maps, nulls and strings"),
        }
    }

    /// A chain of `depth` maps nested through the first of their keys, each
    /// beside the `others` as more entries.
    fn keyed_chain(depth: usize, others: &[Enc]) -> Enc {
        let mut tree = Enc::Null;
        for _ in 0..depth {
            let mut entries = vec![(tree, Enc::text("v"))];
            entries.extend(others.iter().map(|key| (key.clone(), Enc::Null)));
            tree = Enc::Map(entries);
        }
        tree
    }

    /// Chains of maps nested through map keys, with entries that order by
    /// their key bytes, write as the previous recursive encoder wrote them,
    /// by both routes.
    #[test]
    fn maps_nested_through_keys_write_as_the_recursive_encoder_did() {
        let limits = Limits::new(u64::MAX);
        let canonical = Canonicalizer::default();
        let others = [Enc::text("z"), Enc::Null, Enc::text("a")];
        for depth in 1..=12 {
            for others in [&others[..0], &others[..1], &others[..]] {
                let tree = keyed_chain(depth, others);
                let expected = reference_text(&tree);
                assert_eq!(
                    filament_canonical::to_vec(&tree, limits).ok(),
                    Some(expected.clone().into_bytes()),
                    "depth {depth}, {} more entries",
                    others.len()
                );
                assert_eq!(
                    canonical.written(&tree, limits),
                    Some(expected.into_bytes())
                );
            }
        }
    }

    /// Maps nested through map keys 200,000 deep encode on a small stack, and
    /// the encoder and the direct writer give the same bytes.
    #[test]
    fn deep_maps_nested_through_keys_encode_on_a_small_stack() {
        on_small_stack(|| {
            let limits = Limits::new(u64::MAX);
            let tree = keyed_chain(DEEP, &[]);
            let encoded = filament_canonical::to_vec(&tree, limits).expect("the chain encodes");
            assert_eq!(
                Canonicalizer::default().written(&tree, limits),
                Some(encoded)
            );
        });
    }

    /// Maps of two entries nested through map keys, thousands deep, encode on
    /// a small stack in time that follows their number, and the encoder and
    /// the direct writer give the same bytes.
    #[test]
    fn deep_multi_entry_maps_nested_through_keys_encode_on_a_small_stack() {
        on_small_stack(|| {
            let limits = Limits::new(u64::MAX);
            let tree = keyed_chain(4_000, &[Enc::text("z")]);
            let encoded = filament_canonical::to_vec(&tree, limits).expect("the chain encodes");
            assert_eq!(
                Canonicalizer::default().written(&tree, limits),
                Some(encoded)
            );
        });
    }
}
