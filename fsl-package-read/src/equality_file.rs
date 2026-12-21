// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531 "The equality file": the producer's equality witness rows
//! (`equality.json`, `filament.checked-handoff.equality/1`) written beside the
//! checked package and read back for a bytes-only consumer.
//!
//! The rows are Contract IR's `SelectedEqualityApplicationRow`,
//! `SelectedEqualityFactRow` and `SelectedSourceUnitRow`. Their node ids and
//! keys are spelled with the wire node ids of the package
//! (`WireGraph::read_package_bytes`). `read` derives no row from the package
//! bytes, a display name or source text.

use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use std::fmt;
use std::marker::PhantomData;
use std::sync::Arc;

use filament_contract_model::{
    AdmittedEqualityBoundedReadError, CheckedNodeId, CheckedNodeOwner, CheckedOccurrence,
    CheckedPackageV2, CheckedRational, CheckedSourceMapEntry, EqualityDimensionRole,
    EqualityFactWitness, EqualityOperandTypeRole, EqualityUnitRole, LeasedEqualityDecision,
    SelectedEqualityApplicationRow, SelectedEqualityFactRow, SelectedSourceUnitRow,
};
use filament_exact::{
    BoundedQuantityType, Bounds, CardinalityBound, CarriedQuantityType, CollectionKind,
    CollectionType, DecimalType, EffectiveId, EnumShape, FloatType, IeeeWidth, Integer,
    IntegerInterval, Location, MapType, NodeKey, OriginalDeclarationKey, Quantity,
    QuantityCarrier, RationalDomain, RoundingMode, Stop, StorageBudget, TextProfile, TextType,
    UnitId, ValueType, VariantId,
};
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

use crate::exact;
use crate::read::wire_graph;
use crate::wire_id::WireIdError;

/// The format of `equality.json` (FR-531 "The equality file").
pub const EQUALITY_FORMAT: &str = fsl_foundation::wire_format::WireFormat::HandoffEquality.as_str();

/// The equality rows of one package, read from its `equality.json` or taken
/// from the in-process unit that produced them (FR-390, FR-531).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadEqualityRows {
    package: String,
    applications: Vec<SelectedEqualityApplicationRow>,
    facts: Vec<SelectedEqualityFactRow>,
    source_units: Vec<SelectedSourceUnitRow>,
}

/// Why an equality file was not read or written: a closed set.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum EqualityFileRefusal {
    /// Not JSON or not this shape, an unknown or repeated member or row
    /// member, an unknown fact tag or a non-integer number; `detail` names it.
    #[error("the equality file is malformed at {detail}")]
    Malformed {
        /// The member, tag or value the parse stopped at.
        detail: String,
    },
    /// Another `format` string.
    #[error("the equality file has format `{0}`")]
    Format(String),
    /// A row whose node id the package does not hold, or whose application
    /// is not an equality application of the package.
    #[error("the equality file row {index} of `{member}` is not joined to the package")]
    Unjoined {
        /// `applications`, `facts` or `source_units`.
        member: &'static str,
        /// The first row that does not join.
        index: usize,
    },
    /// The caller's bounds stopped the read or write.
    #[error("the equality file read or write stopped: {0:?}")]
    Stopped(Stop),
}

/// Why equality rows are no witness for a slot call (FR-531 "Refusals").
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum EqualityWitnessRefusal {
    /// The supply holds no equality rows.
    #[error("the bare package holds no equality rows")]
    Missing,
    /// The rows join to no equality application of the package.
    #[error("the equality rows join to no equality application of the package")]
    Unknown,
    /// The rows were produced for another package.
    #[error("the equality rows belong to another package")]
    Foreign,
}

/// Failure while admitting one equality decision under the route's bounds.
#[cfg(not(feature = "test-support"))]
pub(crate) enum EqualityDecisionFailure {
    Witness(EqualityWitnessRefusal),
    Stopped(filament_exact::Stop),
}

/// Test-support view of an equality decision admission failure.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub enum EqualityDecisionFailure {
    Witness(EqualityWitnessRefusal),
    Stopped(filament_exact::Stop),
}

// ---- the ordered JSON tree ------------------------------------------------

/// A JSON value whose objects keep member order and refuse a repeated member.
enum Json {
    Null,
    Bool(bool),
    Int(u64),
    Text(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

impl Drop for Json {
    /// Moves every nested value onto one heap stack and drops each with its
    /// children already taken, so dropping a deep value never recurses.
    fn drop(&mut self) {
        filament_walk::drop_children(self, |json, out| match json {
            Json::Array(items) => out.append(items),
            Json::Object(members) => out.extend(members.drain(..).map(|(_, value)| value)),
            Json::Null | Json::Bool(_) | Json::Int(_) | Json::Text(_) => {}
        });
    }
}

/// Clones a [`Json`] bottom-up: an exit rebuilds its array or object from the
/// clones its children left.
struct CloneJson<'j>(PhantomData<&'j Json>);

impl<'j> Fold for CloneJson<'j> {
    type Node = &'j Json;
    type Frame = &'j Json;
    type Out = Json;
    type Err = Infallible;

    fn enter(
        &mut self,
        json: &'j Json,
        kids: &mut Kids<'_, '_, &'j Json>,
    ) -> Result<Entered<&'j Json, Json>, Infallible> {
        Ok(match json {
            Json::Null => Entered::Done(Json::Null),
            Json::Bool(value) => Entered::Done(Json::Bool(*value)),
            Json::Int(value) => Entered::Done(Json::Int(*value)),
            Json::Text(value) => Entered::Done(Json::Text(value.clone())),
            Json::Array(items) => {
                kids.extend(items);
                Entered::Open(json)
            }
            Json::Object(members) => {
                kids.extend(members.iter().map(|(_, value)| value));
                Entered::Open(json)
            }
        })
    }

    fn exit(&mut self, json: &'j Json, built: &mut [Json]) -> Result<Json, Infallible> {
        let mut built = built
            .iter_mut()
            .map(|value| core::mem::replace(value, Json::Null));
        Ok(match json {
            Json::Object(members) => Json::Object(
                members
                    .iter()
                    .map(|(name, _)| name.clone())
                    .zip(&mut built)
                    .collect(),
            ),
            _ => Json::Array(built.collect()),
        })
    }
}

impl Clone for Json {
    fn clone(&self) -> Self {
        match fold(&mut CloneJson(PhantomData), self) {
            Ok(json) => json,
            Err(never) => match never {},
        }
    }
}

impl PartialEq for Json {
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![(self, other)];
        while let Some((left, right)) = pending.pop() {
            match (left, right) {
                (Self::Null, Self::Null) => {}
                (Self::Bool(left), Self::Bool(right)) if left == right => {}
                (Self::Int(left), Self::Int(right)) if left == right => {}
                (Self::Text(left), Self::Text(right)) if left == right => {}
                (Self::Array(left), Self::Array(right)) if left.len() == right.len() => {
                    pending.extend(left.iter().zip(right));
                }
                (Self::Object(left), Self::Object(right)) if left.len() == right.len() => {
                    for ((left_name, left), (right_name, right)) in left.iter().zip(right) {
                        if left_name != right_name {
                            return false;
                        }
                        pending.push((left, right));
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

/// What [`Json`]'s `Debug` still has to write.
enum DebugStep<'j> {
    Value(&'j Json),
    Text(&'static str),
    Name(&'j str),
}

impl fmt::Debug for Json {
    /// Writes the shape `#[derive(Debug)]` gives the value, such as
    /// `Array([Int(1), Object([("a", Null)])])`, from a heap stack.
    ///
    /// It always writes this compact form: `{:#?}` and the debug-hex flags are
    /// ignored, so the output equals the derived one only for plain `{:?}`.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut pending = vec![DebugStep::Value(self)];
        while let Some(step) = pending.pop() {
            match step {
                DebugStep::Text(text) => out.write_str(text)?,
                DebugStep::Name(name) => write!(out, "{name:?}")?,
                DebugStep::Value(Json::Null) => out.write_str("Null")?,
                DebugStep::Value(Json::Bool(value)) => write!(out, "Bool({value:?})")?,
                DebugStep::Value(Json::Int(value)) => write!(out, "Int({value:?})")?,
                DebugStep::Value(Json::Text(value)) => write!(out, "Text({value:?})")?,
                DebugStep::Value(Json::Array(items)) => {
                    out.write_str("Array([")?;
                    pending.push(DebugStep::Text("])"));
                    for (index, item) in items.iter().enumerate().rev() {
                        pending.push(DebugStep::Value(item));
                        if index > 0 {
                            pending.push(DebugStep::Text(", "));
                        }
                    }
                }
                DebugStep::Value(Json::Object(members)) => {
                    out.write_str("Object([")?;
                    pending.push(DebugStep::Text("])"));
                    for (index, (name, value)) in members.iter().enumerate().rev() {
                        pending.push(DebugStep::Text(")"));
                        pending.push(DebugStep::Value(value));
                        pending.push(DebugStep::Text(", "));
                        pending.push(DebugStep::Name(name));
                        pending.push(DebugStep::Text("("));
                        if index > 0 {
                            pending.push(DebugStep::Text(", "));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

impl Serialize for Json {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::{SerializeMap, SerializeSeq};
        match self {
            Self::Null => serializer.serialize_unit(),
            Self::Bool(value) => serializer.serialize_bool(*value),
            Self::Int(value) => serializer.serialize_u64(*value),
            Self::Text(value) => serializer.serialize_str(value),
            Self::Array(items) => {
                let mut seq = serializer.serialize_seq(Some(items.len()))?;
                for item in items {
                    seq.serialize_element(item)?;
                }
                seq.end()
            }
            Self::Object(members) => {
                let mut map = serializer.serialize_map(Some(members.len()))?;
                for (name, value) in members {
                    map.serialize_entry(name, value)?;
                }
                map.end()
            }
        }
    }
}

impl<'de> Deserialize<'de> for Json {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Visitor;
        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = Json;
            fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter
                    .write_str("null, a boolean, an unsigned integer, text, an array or an object")
            }
            fn visit_unit<E>(self) -> Result<Json, E> {
                Ok(Json::Null)
            }
            fn visit_bool<E>(self, value: bool) -> Result<Json, E> {
                Ok(Json::Bool(value))
            }
            fn visit_u64<E>(self, value: u64) -> Result<Json, E> {
                Ok(Json::Int(value))
            }
            fn visit_str<E>(self, value: &str) -> Result<Json, E> {
                Ok(Json::Text(value.to_owned()))
            }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Json, A::Error> {
                let mut items = Vec::new();
                while let Some(item) = seq.next_element()? {
                    items.push(item);
                }
                Ok(Json::Array(items))
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Json, A::Error> {
                let mut members: Vec<(String, Json)> = Vec::new();
                while let Some(name) = map.next_key::<String>()? {
                    if members.iter().any(|(held, _)| *held == name) {
                        return Err(serde::de::Error::custom(format!(
                            "repeated member `{name}`"
                        )));
                    }
                    members.push((name, map.next_value()?));
                }
                Ok(Json::Object(members))
            }
        }
        deserializer.deserialize_any(Visitor)
    }
}

/// What a decode stopped at.
#[derive(Debug)]
enum Bad {
    Malformed(String),
    /// A node id or key the package does not hold.
    Unjoined,
    /// The caller's bounds stopped the codec.
    Stopped(Stop),
}

/// A kernel refusal of the parts as no such value is a malformed file; every
/// other stop is the caller's and propagates.
impl From<Stop> for Bad {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Semantic(refusal) => Self::Malformed(format!("{refusal:?}")),
            stop => Self::Stopped(stop),
        }
    }
}

fn malformed<T>(detail: impl Into<String>) -> Result<T, Bad> {
    Err(Bad::Malformed(detail.into()))
}

fn object(members: Vec<(&str, Json)>) -> Json {
    Json::Object(
        members
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value))
            .collect(),
    )
}

fn text(value: impl Into<String>) -> Json {
    Json::Text(value.into())
}

fn count(value: usize) -> Json {
    Json::Int(value as u64)
}

fn of<T: Serialize>(value: &T) -> Result<Json, Bad> {
    let bytes = serde_json::to_vec(value).map_err(|e| Bad::Malformed(e.to_string()))?;
    serde_json::from_slice(&bytes).map_err(|e| Bad::Malformed(e.to_string()))
}

fn to<T: for<'de> Deserialize<'de>>(json: &Json, what: &str) -> Result<T, Bad> {
    let bytes = serde_json::to_vec(json).map_err(|e| Bad::Malformed(e.to_string()))?;
    serde_json::from_slice(&bytes).or_else(|_| malformed(what))
}

impl Json {
    /// The members named `names`, which the object holds exactly.
    fn members(&self, names: &[&str]) -> Result<Vec<&Json>, Bad> {
        let Self::Object(held) = self else {
            return malformed("an object");
        };
        if held.len() != names.len() {
            return malformed(format!("members {names:?}"));
        }
        names
            .iter()
            .map(|name| match held.iter().find(|(held, _)| held == name) {
                Some((_, value)) => Ok(value),
                None => malformed(format!("member `{name}`")),
            })
            .collect()
    }

    fn text(&self) -> Result<&str, Bad> {
        match self {
            Self::Text(value) => Ok(value),
            _ => malformed("text"),
        }
    }

    fn int(&self) -> Result<u64, Bad> {
        match self {
            Self::Int(value) => Ok(*value),
            _ => malformed("an integer"),
        }
    }

    fn index(&self) -> Result<usize, Bad> {
        usize::try_from(self.int()?).or_else(|_| malformed("an index"))
    }

    fn boolean(&self) -> Result<bool, Bad> {
        match self {
            Self::Bool(value) => Ok(*value),
            _ => malformed("a boolean"),
        }
    }

    fn array(&self) -> Result<&[Json], Bad> {
        match self {
            Self::Array(items) => Ok(items),
            _ => malformed("an array"),
        }
    }

    /// A tagged object `{ "kind": tag, ... }`: the table row for its tag and
    /// the members that row names.
    #[ix_trace_rs::string_edge]
    fn tagged<'j, 't>(
        &'j self,
        table: &'t [(&'t str, &'t [&'t str])],
    ) -> Result<(&'t str, Vec<&'j Json>), Bad> {
        let Self::Object(held) = self else {
            return malformed("a tagged object");
        };
        let Some((_, Json::Text(tag))) = held.iter().find(|(name, _)| name == "kind") else {
            return malformed("member `kind`");
        };
        let Some((tag, names)) = table.iter().find(|(known, _)| known == tag) else {
            return malformed(format!("tag `{tag}`"));
        };
        let mut all = vec!["kind"];
        all.extend(names.iter().copied());
        let members = self.members(&all)?;
        Ok((tag, members.into_iter().skip(1).collect()))
    }
}

// ---- node joins -----------------------------------------------------------

/// The package's nodes in both directions, for spelling a key as the wire
/// node id and back, and the package's equality applications, under the
/// caller's bounds.
struct Joins<'b> {
    ids: BTreeMap<NodeKey, CheckedNodeId>,
    keys: BTreeMap<CheckedNodeId, NodeKey>,
    equality: BTreeSet<CheckedNodeId>,
    bounds: &'b Bounds,
    storage: &'b StorageBudget,
}

impl<'b> Joins<'b> {
    fn of_package(
        package: &CheckedPackageV2,
        bounds: &'b Bounds,
        storage: &'b StorageBudget,
    ) -> Result<Self, EqualityFileRefusal> {
        let refuse = |error: WireIdError| match error {
            WireIdError::Stopped(stop) => EqualityFileRefusal::Stopped(stop),
            _ => EqualityFileRefusal::Malformed {
                detail: "the package's node keys".to_owned(),
            },
        };
        let graph = wire_graph(package, bounds, storage).map_err(refuse)?;
        let mut ids = BTreeMap::new();
        let mut keys = BTreeMap::new();
        for node in &package.resolved_graph().nodes {
            let key = graph.key(&node.node_id, bounds, storage).map_err(refuse)?;
            ids.insert(key.clone(), node.node_id.clone());
            keys.insert(node.node_id.clone(), key);
        }
        let equality = package
            .checked_term_data()
            .map(|data| {
                data.equality_decisions
                    .iter()
                    .map(|decision| decision.application.clone())
                    .collect()
            })
            .unwrap_or_default();
        Ok(Self {
            ids,
            keys,
            equality,
            bounds,
            storage,
        })
    }

    fn id(&self, key: &NodeKey) -> Result<&CheckedNodeId, Bad> {
        self.ids
            .get(key)
            .map_or_else(|| malformed("a node the package does not name"), Ok)
    }

    fn node_id(&self, key: &NodeKey) -> Result<Json, Bad> {
        of(self.id(key)?)
    }

    fn held(&self, json: &Json) -> Result<(CheckedNodeId, NodeKey), Bad> {
        let id: CheckedNodeId = to(json, "a node id")?;
        let key = self.keys.get(&id).cloned().ok_or(Bad::Unjoined)?;
        Ok((id, key))
    }
}

/// The identity grammar used inside an Exact value type. Equality rows use
/// package references; source declaration rows retain the producer's original
/// opaque values, which need not name nodes of the emitted graph.
/// Both grammars build kernel values under the caller's bounds.
trait TypeKeys {
    fn write_key(&self, key: &NodeKey) -> Result<Json, Bad>;
    fn read_key(&self, json: &Json) -> Result<NodeKey, Bad>;
    fn bounds(&self) -> &Bounds;
    fn storage(&self) -> &StorageBudget;
}

impl TypeKeys for Joins<'_> {
    fn write_key(&self, key: &NodeKey) -> Result<Json, Bad> {
        self.node_id(key)
    }

    fn read_key(&self, json: &Json) -> Result<NodeKey, Bad> {
        self.held(json).map(|(_, key)| key)
    }

    fn bounds(&self) -> &Bounds {
        self.bounds
    }

    fn storage(&self) -> &StorageBudget {
        self.storage
    }
}

// A node identity uses an object and a path array at each nesting level.
// Bound both bridges before recursive serde work; the shared text codec itself
// traverses opaque identities iteratively, without constructing a JSON Value.
const ORIGINAL_KEY_NESTING_LIMIT: usize = 32;

struct OriginalKeys<'b> {
    bounds: &'b Bounds,
    storage: &'b StorageBudget,
}

fn original_key_depth(key: &NodeKey) -> Result<(), Bad> {
    let mut stack = Vec::new();
    stack
        .try_reserve_exact(ORIGINAL_KEY_NESTING_LIMIT)
        .map_err(|_| Bad::Malformed("original node identity depth storage".into()))?;
    stack.push(key.view().path());
    while let Some(top) = stack.last_mut() {
        match top.next() {
            Some(filament_exact::PathSegmentView::Node(view)) => {
                if stack.len() == ORIGINAL_KEY_NESTING_LIMIT {
                    return malformed("original node identity nesting limit");
                }
                stack.push(view.path());
            }
            Some(filament_exact::PathSegmentView::Text(_)) => {}
            None => {
                stack.pop();
            }
        }
    }
    Ok(())
}

fn original_json_depth(json: &Json) -> Result<(), Bad> {
    let mut pending = vec![(json, 1_usize)];
    while let Some((value, depth)) = pending.pop() {
        let children = match value {
            Json::Array(items) => {
                if depth > 2 * ORIGINAL_KEY_NESTING_LIMIT {
                    return malformed("original node identity nesting limit");
                }
                pending
                    .try_reserve(items.len())
                    .map_err(|_| Bad::Malformed("original node identity depth storage".into()))?;
                pending.extend(items.iter().map(|item| (item, depth + 1)));
                continue;
            }
            Json::Object(members) => members,
            _ => continue,
        };
        if depth > 2 * ORIGINAL_KEY_NESTING_LIMIT {
            return malformed("original node identity nesting limit");
        }
        pending
            .try_reserve(children.len())
            .map_err(|_| Bad::Malformed("original node identity depth storage".into()))?;
        pending.extend(children.iter().map(|(_, value)| (value, depth + 1)));
    }
    Ok(())
}

impl TypeKeys for OriginalKeys<'_> {
    fn write_key(&self, key: &NodeKey) -> Result<Json, Bad> {
        original_key_depth(key)?;
        let text = fsl_foundation::node_wire::node_key_to_text(key, self.bounds, self.storage)?;
        serde_json::from_str(text.as_str())
            .map_err(|_| Bad::Malformed("an original node identity".into()))
    }

    fn read_key(&self, json: &Json) -> Result<NodeKey, Bad> {
        original_json_depth(json)?;
        let text = serde_json::to_string(json)
            .map_err(|_| Bad::Malformed("an original node identity".into()))?;
        Ok(fsl_foundation::node_wire::node_key_from_text(
            &text,
            self.bounds,
            self.storage,
        )?)
    }

    fn bounds(&self) -> &Bounds {
        self.bounds
    }

    fn storage(&self) -> &StorageBudget {
        self.storage
    }
}

/// The existing complete Exact value-type grammar with original opaque keys.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(transparent)]
pub(crate) struct OriginalValueType(Json);

/// An original opaque key, using the shared structural-value codec.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(transparent)]
pub(crate) struct OriginalNodeKey(Json);

/// Why an original value type or key was not spelled or read.
#[derive(Clone, Debug, thiserror::Error)]
pub(crate) enum OriginalValueTypeError {
    /// Not an original Exact value type or key.
    #[error("a malformed original Exact value type")]
    Malformed,
    /// The caller's bounds stopped the codec.
    #[error("the original Exact value type codec stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Bad> for OriginalValueTypeError {
    fn from(bad: Bad) -> Self {
        match bad {
            Bad::Stopped(stop) => Self::Stopped(stop),
            Bad::Malformed(_) | Bad::Unjoined => Self::Malformed,
        }
    }
}

impl OriginalNodeKey {
    pub(crate) fn of(
        key: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, OriginalValueTypeError> {
        Ok(Self(OriginalKeys { bounds, storage }.write_key(key)?))
    }

    pub(crate) fn key(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<NodeKey, OriginalValueTypeError> {
        Ok(OriginalKeys { bounds, storage }.read_key(&self.0)?)
    }
}

impl OriginalValueType {
    pub(crate) fn of_enum_shape(
        shape: &filament_exact::EnumShape,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, OriginalValueTypeError> {
        Ok(Self(enum_shape(&OriginalKeys { bounds, storage }, shape)?))
    }

    pub(crate) fn of(
        value: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, OriginalValueTypeError> {
        Ok(Self(value_type(&OriginalKeys { bounds, storage }, value)?))
    }

    pub(crate) fn value(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ValueType, OriginalValueTypeError> {
        Ok(value_type_from(&OriginalKeys { bounds, storage }, &self.0)?)
    }
}

// ---- leaf encodings -------------------------------------------------------

/// The canonical decimal spelling of `value`.
fn decimal(joins: &impl TypeKeys, value: &Integer) -> Result<Json, Bad> {
    Ok(text(
        value
            .to_decimal_text(joins.bounds(), joins.storage())?
            .as_str(),
    ))
}

fn unit_id(joins: &impl TypeKeys, unit: &UnitId, compound: bool) -> Result<Json, Bad> {
    match unit {
        UnitId::Declared(key) => Ok(object(vec![
            ("kind", text("declared")),
            ("node", joins.write_key(key)?),
        ])),
        UnitId::Compound(terms) if compound => {
            let terms = terms
                .iter()
                .map(|(key, exponent)| {
                    Ok(object(vec![
                        ("node", joins.write_key(key)?),
                        ("exponent", decimal(joins, exponent)?),
                    ]))
                })
                .collect::<Result<Vec<_>, Bad>>()?;
            Ok(object(vec![
                ("kind", text("compound")),
                ("terms", Json::Array(terms)),
            ]))
        }
        UnitId::Compound(_) => malformed("a compound unit in a source unit row"),
    }
}

#[ix_trace_rs::string_edge]

fn unit_from(joins: &impl TypeKeys, json: &Json, compound: bool) -> Result<UnitId, Bad> {
    let (tag, members) = json.tagged(&[("declared", &["node"]), ("compound", &["terms"])])?;
    if tag == "declared" {
        return Ok(UnitId::Declared(joins.read_key(members[0])?));
    }
    if !compound {
        return malformed("a compound unit in a source unit row");
    }
    let terms = members[0]
        .array()?
        .iter()
        .map(|term| {
            let parts = term.members(&["node", "exponent"])?;
            Ok((joins.read_key(parts[0])?, integer(joins, parts[1])?))
        })
        .collect::<Result<Vec<_>, Bad>>()?;
    Ok(UnitId::from_compound_terms(
        terms,
        joins.bounds(),
        joins.storage(),
    )?)
}

#[ix_trace_rs::string_edge]

fn canonical_integer(spelling: &str) -> bool {
    let digits = spelling.strip_prefix('-').unwrap_or(spelling);
    !digits.is_empty()
        && digits.bytes().all(|byte| byte.is_ascii_digit())
        && (digits == "0" || !digits.starts_with('0'))
        && spelling != "-0"
}

fn integer(joins: &impl TypeKeys, json: &Json) -> Result<Integer, Bad> {
    let spelling = json.text()?;
    if !canonical_integer(spelling) {
        return malformed(format!("integer `{spelling}`"));
    }
    exact::integer(spelling, joins.bounds(), joins.storage())?
        .map_or_else(|| malformed(format!("integer `{spelling}`")), Ok)
}

/// The encoding of a canonical rational; the writer refuses what the reader
/// refuses.
fn rational(value: &CheckedRational) -> Result<Json, Bad> {
    let json = object(vec![
        ("numerator", text(&*value.numerator)),
        ("denominator", text(&*value.denominator)),
    ]);
    rational_from(&json)?;
    Ok(json)
}

#[ix_trace_rs::string_edge]

fn rational_from(json: &Json) -> Result<CheckedRational, Bad> {
    let parts = json.members(&["numerator", "denominator"])?;
    let (numerator, denominator) = (parts[0].text()?, parts[1].text()?);
    if !canonical_integer(numerator)
        || !canonical_integer(denominator)
        || denominator.starts_with('-')
        || denominator == "0"
    {
        return malformed("a checked rational");
    }
    Ok(CheckedRational {
        numerator: numerator.into(),
        denominator: denominator.into(),
    })
}

fn location(joins: &Joins<'_>, value: &Location) -> Result<Json, Bad> {
    Ok(object(vec![
        ("node", joins.node_id(value.node())?),
        (
            "occurrence",
            object(vec![
                ("role", text(value.occurrence().role().as_str())),
                ("ordinal", Json::Int(value.occurrence().ordinal())),
            ]),
        ),
    ]))
}

fn location_from(joins: &Joins<'_>, json: &Json) -> Result<Location, Bad> {
    let parts = json.members(&["node", "occurrence"])?;
    let occurrence = parts[1].members(&["role", "ordinal"])?;
    let origin = exact::origin(
        occurrence[0].text()?,
        occurrence[1].int()?,
        joins.bounds,
        joins.storage,
    )?;
    Ok(Location::construct(
        joins.held(parts[0])?.1,
        origin,
        joins.bounds,
        joins.storage,
    )?)
}

fn effective(value: &EffectiveId) -> Json {
    let chain = value
        .owner_chain()
        .iter()
        .map(|link| {
            object(vec![
                ("package", text(link.package())),
                ("node", text(link.node())),
            ])
        })
        .collect();
    object(vec![("chain", Json::Array(chain))])
}

fn effective_from(joins: &impl TypeKeys, json: &Json) -> Result<EffectiveId, Bad> {
    let (bounds, storage) = (joins.bounds(), joins.storage());
    let mut chain = json.members(&["chain"])?[0].array()?.iter();
    let link = |json: &Json| -> Result<OriginalDeclarationKey, Bad> {
        let parts = json.members(&["package", "node"])?;
        Ok(exact::original_key(
            parts[0].text()?,
            parts[1].text()?,
            bounds,
            storage,
        )?)
    };
    let Some(first) = chain.next() else {
        return malformed("an empty effective id");
    };
    let mut id = exact::effective_id(None, link(first)?, bounds, storage)?;
    for next in chain {
        id = exact::effective_id(Some(&id), link(next)?, bounds, storage)?;
    }
    Ok(id)
}

const ROUNDINGS: [(&str, RoundingMode); 6] = [
    ("exact", RoundingMode::Exact),
    ("toward_zero", RoundingMode::TowardZero),
    ("toward_positive", RoundingMode::TowardPositive),
    ("toward_negative", RoundingMode::TowardNegative),
    ("nearest_even", RoundingMode::NearestEven),
    ("nearest_away", RoundingMode::NearestAway),
];

const PROFILES: [(&str, TextProfile); 6] = [
    ("unicode_scalars", TextProfile::UnicodeScalars),
    ("nfc", TextProfile::Nfc),
    ("nfd", TextProfile::Nfd),
    ("nfkc", TextProfile::Nfkc),
    ("nfkd", TextProfile::Nfkd),
    ("binary_utf8", TextProfile::BinaryUtf8),
];

const KINDS: [(&str, CollectionKind); 4] = [
    ("sequence", CollectionKind::Sequence),
    ("set", CollectionKind::Set),
    ("bag", CollectionKind::Bag),
    ("ordered_set", CollectionKind::OrderedSet),
];

const WIDTHS: [(&str, IeeeWidth); 2] = [
    ("binary32", IeeeWidth::Binary32),
    ("binary64", IeeeWidth::Binary64),
];

fn spelled<T: Copy + PartialEq>(table: &[(&'static str, T)], value: T) -> Result<Json, Bad> {
    table
        .iter()
        .find(|(_, held)| *held == value)
        .map(|(name, _)| text(*name))
        .map_or_else(|| malformed("an unlisted enumerator"), Ok)
}

fn unspelled<T: Copy>(table: &[(&'static str, T)], json: &Json) -> Result<T, Bad> {
    let name = json.text()?;
    table
        .iter()
        .find(|(known, _)| *known == name)
        .map(|(_, value)| *value)
        .map_or_else(|| malformed(format!("`{name}`")), Ok)
}

fn interval(joins: &impl TypeKeys, value: &IntegerInterval) -> Result<Json, Bad> {
    Ok(object(vec![
        ("lower", decimal(joins, value.lower())?),
        ("upper", decimal(joins, value.upper())?),
    ]))
}

/// `[lower, upper]` spelled by `lower` and `upper`.
fn interval_of(joins: &impl TypeKeys, lower: &Json, upper: &Json) -> Result<IntegerInterval, Bad> {
    exact::interval(
        integer(joins, lower)?,
        integer(joins, upper)?,
        joins.bounds(),
        joins.storage(),
    )?
    .map_or_else(|| malformed("an empty interval"), Ok)
}

fn interval_from(joins: &impl TypeKeys, json: &Json) -> Result<IntegerInterval, Bad> {
    let parts = json.members(&["lower", "upper"])?;
    interval_of(joins, parts[0], parts[1])
}

/// The rational domain over the spelled intervals.
fn rational_domain_from(
    joins: &impl TypeKeys,
    numerator: &Json,
    denominator: &Json,
    what: &str,
) -> Result<RationalDomain, Bad> {
    exact::rational_domain(
        interval_from(joins, numerator)?,
        interval_from(joins, denominator)?,
        joins.bounds(),
        joins.storage(),
    )?
    .map_or_else(|| malformed(what), Ok)
}

/// The decimal type the members spell.
fn decimal_type_from(
    joins: &impl TypeKeys,
    lower: &Json,
    upper: &Json,
    min_scale: u64,
    max_scale: u64,
    rounding: &Json,
    what: &str,
) -> Result<DecimalType, Bad> {
    DecimalType::from_bounds(
        integer(joins, lower)?,
        integer(joins, upper)?,
        min_scale,
        max_scale,
        unspelled(&ROUNDINGS, rounding)?,
        joins.bounds(),
        joins.storage(),
    )?
    .or_else(|_| malformed(what))
}

struct WriteValueTypes<'k, 'v, K: TypeKeys> {
    joins: &'k K,
    value: PhantomData<&'v ValueType>,
}

enum WriteTypeFrame {
    Option,
    Collection(Json, Option<CardinalityBound>),
    Map(Option<CardinalityBound>),
}

impl<'v, K: TypeKeys> Fold for WriteValueTypes<'_, 'v, K> {
    type Node = &'v ValueType;
    type Frame = WriteTypeFrame;
    type Out = Json;
    type Err = Bad;

    #[implements("FR-531-AC-17", "FR-531-AC-18")]
    fn enter(
        &mut self,
        value: &'v ValueType,
        kids: &mut Kids<'_, '_, &'v ValueType>,
    ) -> Result<Entered<WriteTypeFrame, Json>, Bad> {
        Ok(match value {
            ValueType::Option(element) => {
                kids.push(element);
                Entered::Open(WriteTypeFrame::Option)
            }
            ValueType::Collection(collection) => {
                let kind = spelled(&KINDS, collection.kind())?;
                kids.push(collection.element());
                Entered::Open(WriteTypeFrame::Collection(kind, collection.bound()))
            }
            ValueType::Map(map) => {
                kids.push(map.key());
                kids.push(map.values());
                Entered::Open(WriteTypeFrame::Map(map.bound()))
            }
            leaf => Entered::Done(flat_value_type(self.joins, leaf)?),
        })
    }

    #[implements("FR-531-AC-17", "FR-531-AC-18")]
    fn exit(&mut self, frame: WriteTypeFrame, kids: &mut [Json]) -> Result<Json, Bad> {
        let mut taken = kids
            .iter_mut()
            .map(|kid| core::mem::replace(kid, Json::Null));
        let Some(first) = taken.next() else {
            return malformed("a nested type");
        };
        Ok(match frame {
            WriteTypeFrame::Option => object(vec![("kind", text("option")), ("element", first)]),
            WriteTypeFrame::Collection(kind, bound) => object(vec![
                ("kind", text("collection")),
                ("collection", kind),
                ("element", first),
                ("bound", cardinality(bound)),
            ]),
            WriteTypeFrame::Map(bound) => {
                let Some(values) = taken.next() else {
                    return malformed("a map value type");
                };
                object(vec![
                    ("kind", text("map")),
                    ("key", first),
                    ("values", values),
                    ("bound", cardinality(bound)),
                ])
            }
        })
    }
}

#[implements("FR-531-AC-17", "FR-531-AC-18")]
fn value_type(joins: &impl TypeKeys, value: &ValueType) -> Result<Json, Bad> {
    fold(
        &mut WriteValueTypes {
            joins,
            value: PhantomData,
        },
        value,
    )
}

#[implements("FR-531-AC-17", "FR-531-AC-18")]
fn flat_value_type(joins: &impl TypeKeys, value: &ValueType) -> Result<Json, Bad> {
    let simple = |tag: &str| Ok(object(vec![("kind", text(tag))]));
    match value {
        ValueType::Boolean => simple("boolean"),
        ValueType::Integer => simple("integer"),
        ValueType::String => simple("string"),
        ValueType::Uuid => simple("uuid"),
        ValueType::Timestamp => simple("timestamp"),
        ValueType::Bytes => simple("bytes"),
        ValueType::JsonObject => simple("json_object"),
        ValueType::ClockReference => simple("clock_reference"),
        ValueType::Int(range) => {
            let mut json = interval(joins, range)?;
            let Json::Object(members) = &mut json else {
                return malformed("an interval");
            };
            members.insert(0, ("kind".to_owned(), text("int")));
            Ok(json)
        }
        ValueType::Rational(domain) => Ok(object(vec![
            ("kind", text("rational")),
            ("numerator", interval(joins, domain.numerator())?),
            ("denominator", interval(joins, domain.denominator())?),
        ])),
        ValueType::Decimal(shape) => Ok(object(vec![
            ("kind", text("decimal")),
            ("lower", decimal(joins, shape.lower())?),
            ("upper", decimal(joins, shape.upper())?),
            ("min_scale", Json::Int(shape.min_scale().into())),
            ("max_scale", Json::Int(shape.max_scale().into())),
            ("rounding", spelled(&ROUNDINGS, shape.rounding())?),
        ])),
        ValueType::Float(float) => Ok(object(vec![
            ("kind", text("float")),
            ("width", spelled(&WIDTHS, float.width())?),
            ("rounding", spelled(&ROUNDINGS, float.rounding())?),
        ])),
        ValueType::Quantity(unit) => Ok(object(vec![
            ("kind", text("quantity")),
            ("unit", unit_id(joins, unit, true)?),
        ])),
        ValueType::Text(shape) => Ok(object(vec![
            ("kind", text("text")),
            ("min", Json::Int(shape.min())),
            ("max", Json::Int(shape.max())),
            ("profile", spelled(&PROFILES, shape.profile())?),
        ])),
        ValueType::Enum(shape) => enum_shape(joins, shape),
        ValueType::Composite(key) => Ok(object(vec![
            ("kind", text("composite")),
            ("node", joins.write_key(key)?),
        ])),
        ValueType::Reference(id) => Ok(object(vec![
            ("kind", text("reference")),
            ("effective", effective(id)),
        ])),
        ValueType::Population(maximum) => Ok(object(vec![
            ("kind", text("population")),
            ("maximum", maximum.map_or(Json::Null, Json::Int)),
        ])),
        ValueType::CarriedQuantity(carried) => Ok(object(vec![
            ("kind", text("carried_quantity")),
            ("unit", unit_id(joins, carried.unit(), true)?),
            ("carrier", carrier(joins, carried.carrier())?),
        ])),
        ValueType::BoundedQuantity(bounded) => Ok(object(vec![
            ("kind", text("bounded_quantity")),
            ("unit", unit_id(joins, bounded.unit(), true)?),
            ("min", bound_quantity(joins, bounded.min())?),
            ("max", bound_quantity(joins, bounded.max())?),
        ])),
        ValueType::Option(_) | ValueType::Collection(_) | ValueType::Map(_) => {
            malformed("a leaf value type")
        }
    }
}

fn enum_shape(joins: &impl TypeKeys, shape: &filament_exact::EnumShape) -> Result<Json, Bad> {
    let variants = shape
        .variants()
        .map(|variant| {
            Ok(object(vec![
                ("owner", joins.write_key(variant.owner())?),
                ("case", text(variant.case())),
            ]))
        })
        .collect::<Result<Vec<_>, Bad>>()?;
    Ok(object(vec![
        ("kind", text("enum")),
        ("ordered", Json::Bool(shape.is_ordered())),
        ("variants", Json::Array(variants)),
    ]))
}

fn cardinality(bound: Option<CardinalityBound>) -> Json {
    bound.map_or(Json::Null, |bound| {
        object(vec![
            ("minimum", Json::Int(bound.minimum())),
            ("maximum", Json::Int(bound.maximum())),
        ])
    })
}

fn cardinality_from(json: &Json) -> Result<Option<CardinalityBound>, Bad> {
    match json {
        Json::Null => Ok(None),
        other => {
            let parts = other.members(&["minimum", "maximum"])?;
            CardinalityBound::new(parts[0].int()?, parts[1].int()?)
                .map(Some)
                .or_else(|_| malformed("an empty bound"))
        }
    }
}

fn carrier(joins: &impl TypeKeys, value: &QuantityCarrier) -> Result<Json, Bad> {
    Ok(match value {
        QuantityCarrier::Decimal(shape) => object(vec![
            ("kind", text("decimal")),
            ("lower", decimal(joins, shape.lower())?),
            ("upper", decimal(joins, shape.upper())?),
            ("min_scale", Json::Int(shape.min_scale().into())),
            ("max_scale", Json::Int(shape.max_scale().into())),
            ("rounding", spelled(&ROUNDINGS, shape.rounding())?),
        ]),
        QuantityCarrier::Integer { domain, rounding } => object(vec![
            ("kind", text("integer")),
            ("lower", decimal(joins, domain.lower())?),
            ("upper", decimal(joins, domain.upper())?),
            ("rounding", spelled(&ROUNDINGS, *rounding)?),
        ]),
        QuantityCarrier::Rational(domain) => object(vec![
            ("kind", text("rational")),
            ("numerator", interval(joins, domain.numerator())?),
            ("denominator", interval(joins, domain.denominator())?),
        ]),
    })
}

const CARRIERS: &[(&str, &[&str])] = &[
    (
        "decimal",
        &["lower", "upper", "min_scale", "max_scale", "rounding"],
    ),
    ("integer", &["lower", "upper", "rounding"]),
    ("rational", &["numerator", "denominator"]),
];

#[ix_trace_rs::string_edge]

fn carrier_from(joins: &impl TypeKeys, json: &Json) -> Result<QuantityCarrier, Bad> {
    let (tag, m) = json.tagged(CARRIERS)?;
    let scale = |json: &Json| -> Result<u64, Bad> {
        u32::try_from(json.int()?)
            .map(u64::from)
            .or_else(|_| malformed("a decimal scale"))
    };
    Ok(match tag {
        "decimal" => QuantityCarrier::Decimal(decimal_type_from(
            joins,
            m[0],
            m[1],
            scale(m[2])?,
            scale(m[3])?,
            m[4],
            "a decimal carrier",
        )?),
        "integer" => QuantityCarrier::Integer {
            domain: interval_of(joins, m[0], m[1])?,
            rounding: unspelled(&ROUNDINGS, m[2])?,
        },
        _ => QuantityCarrier::Rational(rational_domain_from(
            joins,
            m[0],
            m[1],
            "a rational carrier",
        )?),
    })
}

fn bound_quantity(joins: &impl TypeKeys, value: Option<&Quantity>) -> Result<Json, Bad> {
    let Some(quantity) = value else {
        return Ok(Json::Null);
    };
    let (bounds, storage) = (joins.bounds(), joins.storage());
    let magnitude = quantity.magnitude();
    let numerator = magnitude.numerator().to_decimal_text(bounds, storage)?;
    let denominator = magnitude.denominator().to_decimal_text(bounds, storage)?;
    Ok(object(vec![
        (
            "magnitude",
            rational(&CheckedRational {
                numerator: numerator.as_str().into(),
                denominator: denominator.as_str().into(),
            })?,
        ),
        ("unit", unit_id(joins, quantity.unit(), true)?),
    ]))
}

fn bound_quantity_from(joins: &impl TypeKeys, json: &Json) -> Result<Option<Quantity>, Bad> {
    if matches!(json, Json::Null) {
        return Ok(None);
    }
    let parts = json.members(&["magnitude", "unit"])?;
    let magnitude = rational_from(parts[0])?;
    let magnitude = exact::ratio(
        &integer(joins, &text(&*magnitude.numerator))?,
        &integer(joins, &text(&*magnitude.denominator))?,
        joins.bounds(),
        joins.storage(),
    )?
    .map_or_else(|| malformed("a zero denominator"), Ok)?;
    Ok(Some(Quantity::new(
        magnitude,
        unit_from(joins, parts[1], true)?,
    )))
}

const VALUE_TYPES: &[(&str, &[&str])] = &[
    ("boolean", &[]),
    ("integer", &[]),
    ("string", &[]),
    ("uuid", &[]),
    ("timestamp", &[]),
    ("clock_reference", &[]),
    ("int", &["lower", "upper"]),
    ("rational", &["numerator", "denominator"]),
    (
        "decimal",
        &["lower", "upper", "min_scale", "max_scale", "rounding"],
    ),
    ("float", &["width", "rounding"]),
    ("quantity", &["unit"]),
    ("text", &["min", "max", "profile"]),
    ("enum", &["ordered", "variants"]),
    ("option", &["element"]),
    ("composite", &["node"]),
    ("collection", &["collection", "element", "bound"]),
    ("reference", &["effective"]),
    ("population", &["maximum"]),
    ("carried_quantity", &["unit", "carrier"]),
    ("bounded_quantity", &["unit", "min", "max"]),
    ("map", &["key", "values", "bound"]),
];

/// Reads a value type bottom-up. An option, a collection and a map nest
/// further types; every other tag is a leaf of the walk.
struct ReadValueTypes<'k, 'j, K: TypeKeys> {
    joins: &'k K,
    json: PhantomData<&'j Json>,
}

/// What an open node of [`ReadValueTypes`] keeps for its exit.
enum OpenType<'j> {
    Option,
    Collection(CollectionKind, Option<CardinalityBound>),
    Map(&'j Json),
}

impl<'j, K: TypeKeys> Fold for ReadValueTypes<'_, 'j, K> {
    type Node = &'j Json;
    type Frame = OpenType<'j>;
    type Out = ValueType;
    type Err = Bad;

    fn enter(
        &mut self,
        json: &'j Json,
        kids: &mut Kids<'_, '_, &'j Json>,
    ) -> Result<Entered<OpenType<'j>, ValueType>, Bad> {
        let (tag, m) = json.tagged(VALUE_TYPES)?;
        Ok(match tag {
            "option" => {
                kids.push(m[0]);
                Entered::Open(OpenType::Option)
            }
            "collection" => {
                let bound = cardinality_from(m[2])?;
                let kind = unspelled(&KINDS, m[0])?;
                kids.push(m[1]);
                Entered::Open(OpenType::Collection(kind, bound))
            }
            "map" => {
                kids.push(m[0]);
                kids.push(m[1]);
                Entered::Open(OpenType::Map(m[2]))
            }
            _ => Entered::Done(flat_value_type_from(self.joins, tag, &m)?),
        })
    }

    fn exit(&mut self, open: OpenType<'j>, kids: &mut [ValueType]) -> Result<ValueType, Bad> {
        let mut taken = kids
            .iter_mut()
            .map(|kid| core::mem::replace(kid, ValueType::Boolean));
        let (Some(first), second) = (taken.next(), taken.next()) else {
            return malformed("a nested type");
        };
        let (bounds, storage) = (self.joins.bounds(), self.joins.storage());
        Ok(match (open, second) {
            (OpenType::Option, _) => ValueType::option(first, bounds, storage)?,
            (OpenType::Collection(kind, bound), _) => {
                ValueType::collection(CollectionType::new(kind, first, bound), bounds, storage)?
            }
            (OpenType::Map(bound), Some(values)) => ValueType::map(
                MapType::new(first, values, cardinality_from(bound)?)
                    .or_else(|_| malformed("a map key that nests another type"))?,
                bounds,
                storage,
            )?,
            (OpenType::Map(_), None) => return malformed("a map value type"),
        })
    }
}

#[ix_trace_rs::string_edge]
fn value_type_from(joins: &impl TypeKeys, json: &Json) -> Result<ValueType, Bad> {
    fold(
        &mut ReadValueTypes {
            joins,
            json: PhantomData,
        },
        json,
    )
}

/// The value type of a tag that nests no other type. `m` holds the members
/// the tag's row of [`VALUE_TYPES`] names.
fn flat_value_type_from(joins: &impl TypeKeys, tag: &str, m: &[&Json]) -> Result<ValueType, Bad> {
    let (bounds, storage) = (joins.bounds(), joins.storage());
    let width = |json: &Json| -> Result<u32, Bad> {
        u32::try_from(json.int()?).or_else(|_| malformed("a scale"))
    };
    Ok(match tag {
        "boolean" => ValueType::Boolean,
        "integer" => ValueType::Integer,
        "string" => ValueType::String,
        "uuid" => ValueType::Uuid,
        "timestamp" => ValueType::Timestamp,
        "clock_reference" => ValueType::ClockReference,
        "int" => ValueType::Int(interval_of(joins, m[0], m[1])?),
        "rational" => ValueType::Rational(rational_domain_from(
            joins,
            m[0],
            m[1],
            "a rational denominator below one",
        )?),
        "decimal" => ValueType::Decimal(decimal_type_from(
            joins,
            m[0],
            m[1],
            width(m[2])?.into(),
            width(m[3])?.into(),
            m[4],
            "a decimal type",
        )?),
        "float" => ValueType::Float(FloatType::new(
            unspelled(&WIDTHS, m[0])?,
            unspelled(&ROUNDINGS, m[1])?,
        )),
        "quantity" => ValueType::Quantity(unit_from(joins, m[0], true)?),
        "text" => ValueType::Text(
            TextType::new(m[0].int()?, m[1].int()?, unspelled(&PROFILES, m[2])?)
                .or_else(|_| malformed("text bounds"))?,
        ),
        "enum" => {
            let variants = m[1]
                .array()?
                .iter()
                .map(|variant| {
                    let parts = variant.members(&["owner", "case"])?;
                    Ok(VariantId::construct(
                        joins.read_key(parts[0])?,
                        parts[1].text()?.to_owned(),
                        bounds,
                        storage,
                    )?)
                })
                .collect::<Result<Vec<_>, Bad>>()?;
            ValueType::Enum(EnumShape::construct(
                m[0].boolean()?,
                variants,
                bounds,
                storage,
            )?)
        }
        "composite" => ValueType::Composite(joins.read_key(m[0])?),
        "reference" => ValueType::Reference(effective_from(joins, m[0])?),
        "carried_quantity" => ValueType::carried_quantity(
            CarriedQuantityType::new(unit_from(joins, m[0], true)?, carrier_from(joins, m[1])?),
            bounds,
            storage,
        )?,
        "bounded_quantity" => {
            let unit = unit_from(joins, m[0], true)?;
            let bounded = BoundedQuantityType::construct(
                unit,
                bound_quantity_from(joins, m[1])?,
                bound_quantity_from(joins, m[2])?,
                bounds,
                storage,
            )?;
            ValueType::bounded_quantity(bounded, bounds, storage)?
        }
        _ => ValueType::Population(match m[0] {
            Json::Null => None,
            other => Some(other.int()?),
        }),
    })
}

const OPERAND_ROLES: [(&str, EqualityOperandTypeRole); 2] = [
    ("source", EqualityOperandTypeRole::Source),
    (
        "conversion_target",
        EqualityOperandTypeRole::ConversionTarget,
    ),
];

const UNIT_ROLES: [(&str, EqualityUnitRole); 2] = [
    ("source", EqualityUnitRole::Source),
    ("conversion_target", EqualityUnitRole::ConversionTarget),
];

const DIMENSION_ROLES: [(&str, EqualityDimensionRole); 4] = [
    ("unit_dimension", EqualityDimensionRole::UnitDimension),
    (
        "conversion_dimension",
        EqualityDimensionRole::ConversionDimension,
    ),
    ("compound_base", EqualityDimensionRole::CompoundBase),
    ("base_dimension", EqualityDimensionRole::BaseDimension),
];

fn fact(joins: &Joins<'_>, value: &EqualityFactWitness) -> Result<Json, Bad> {
    use EqualityFactWitness as F;
    Ok(match value {
        F::OperandType { position, role } => object(vec![
            ("kind", text("operand_type")),
            ("position", count(*position)),
            ("role", spelled(&OPERAND_ROLES, *role)?),
        ]),
        F::Unit {
            unit_id: unit,
            quantity_type,
            operand_position,
            role,
        } => object(vec![
            ("kind", text("unit")),
            ("unit_id", unit_id(joins, unit, true)?),
            ("quantity_type", of(quantity_type)?),
            ("operand_position", count(*operand_position)),
            ("role", spelled(&UNIT_ROLES, *role)?),
        ]),
        F::DimensionDeclaration {
            unit_id: unit,
            operand_position,
            role,
            ordinal,
        } => object(vec![
            ("kind", text("dimension_declaration")),
            ("unit_id", unit_id(joins, unit, true)?),
            ("operand_position", count(*operand_position)),
            ("role", spelled(&DIMENSION_ROLES, *role)?),
            ("ordinal", count(*ordinal)),
        ]),
        F::DimensionTerm {
            unit_id: unit,
            operand_position,
            ordinal,
            base,
            base_node,
            exponent,
        } => object(vec![
            ("kind", text("dimension_term")),
            ("unit_id", unit_id(joins, unit, true)?),
            ("operand_position", count(*operand_position)),
            ("ordinal", count(*ordinal)),
            ("base", joins.node_id(base)?),
            ("base_node", of(base_node)?),
            ("exponent", text(&**exponent)),
        ]),
        F::ConversionEdge {
            unit_id: unit,
            operand_position,
            ordinal,
            target,
            target_node,
            scale,
            offset,
        } => object(vec![
            ("kind", text("conversion_edge")),
            ("unit_id", unit_id(joins, unit, true)?),
            ("operand_position", count(*operand_position)),
            ("ordinal", count(*ordinal)),
            ("target", joins.node_id(target)?),
            ("target_node", of(target_node)?),
            ("scale", rational(scale)?),
            ("offset", rational(offset)?),
        ]),
        F::TextPlanType { position, role } => object(vec![
            ("kind", text("text_plan_type")),
            ("position", count(*position)),
            ("role", spelled(&OPERAND_ROLES, *role)?),
        ]),
        F::EnumMember {
            source_declaration,
            source_declaration_node,
            declaration,
            declaration_node,
            member,
            member_node,
            case,
            ordinal,
            ordered,
        } => object(vec![
            ("kind", text("enum_member")),
            ("source_declaration", joins.node_id(source_declaration)?),
            ("source_declaration_node", of(source_declaration_node)?),
            ("declaration", joins.node_id(declaration)?),
            ("declaration_node", of(declaration_node)?),
            ("member", joins.node_id(member)?),
            ("member_node", of(member_node)?),
            ("case", text(&**case)),
            ("ordinal", count(*ordinal)),
            ("ordered", Json::Bool(*ordered)),
        ]),
    })
}

const FACTS: &[(&str, &[&str])] = &[
    ("operand_type", &["position", "role"]),
    (
        "unit",
        &["unit_id", "quantity_type", "operand_position", "role"],
    ),
    (
        "dimension_declaration",
        &["unit_id", "operand_position", "role", "ordinal"],
    ),
    (
        "dimension_term",
        &[
            "unit_id",
            "operand_position",
            "ordinal",
            "base",
            "base_node",
            "exponent",
        ],
    ),
    (
        "conversion_edge",
        &[
            "unit_id",
            "operand_position",
            "ordinal",
            "target",
            "target_node",
            "scale",
            "offset",
        ],
    ),
    ("text_plan_type", &["position", "role"]),
    (
        "enum_member",
        &[
            "source_declaration",
            "source_declaration_node",
            "declaration",
            "declaration_node",
            "member",
            "member_node",
            "case",
            "ordinal",
            "ordered",
        ],
    ),
];

#[ix_trace_rs::string_edge]

fn fact_from(joins: &Joins<'_>, json: &Json) -> Result<EqualityFactWitness, Bad> {
    use EqualityFactWitness as F;
    let (tag, m) = json.tagged(FACTS)?;
    Ok(match tag {
        "operand_type" => F::OperandType {
            position: m[0].index()?,
            role: unspelled(&OPERAND_ROLES, m[1])?,
        },
        "unit" => F::Unit {
            unit_id: unit_from(joins, m[0], true)?,
            quantity_type: joins.held(m[1])?.0,
            operand_position: m[2].index()?,
            role: unspelled(&UNIT_ROLES, m[3])?,
        },
        "dimension_declaration" => F::DimensionDeclaration {
            unit_id: unit_from(joins, m[0], true)?,
            operand_position: m[1].index()?,
            role: unspelled(&DIMENSION_ROLES, m[2])?,
            ordinal: m[3].index()?,
        },
        "dimension_term" => F::DimensionTerm {
            unit_id: unit_from(joins, m[0], true)?,
            operand_position: m[1].index()?,
            ordinal: m[2].index()?,
            base: joins.held(m[3])?.1,
            base_node: joins.held(m[4])?.0,
            exponent: m[5].text()?.into(),
        },
        "conversion_edge" => F::ConversionEdge {
            unit_id: unit_from(joins, m[0], true)?,
            operand_position: m[1].index()?,
            ordinal: m[2].index()?,
            target: joins.held(m[3])?.1,
            target_node: joins.held(m[4])?.0,
            scale: rational_from(m[5])?,
            offset: rational_from(m[6])?,
        },
        "text_plan_type" => F::TextPlanType {
            position: m[0].index()?,
            role: unspelled(&OPERAND_ROLES, m[1])?,
        },
        _ => F::EnumMember {
            source_declaration: joins.held(m[0])?.1,
            source_declaration_node: joins.held(m[1])?.0,
            declaration: joins.held(m[2])?.1,
            declaration_node: joins.held(m[3])?.0,
            member: joins.held(m[4])?.1,
            member_node: joins.held(m[5])?.0,
            case: m[6].text()?.into(),
            ordinal: m[7].index()?,
            ordered: m[8].boolean()?,
        },
    })
}

fn owner_from(json: &Json) -> Result<Option<CheckedNodeOwner>, Bad> {
    match json {
        Json::Null => Ok(None),
        other => {
            other.tagged(&[
                ("model_root", &["identity"]),
                ("source", &["authority", "identity"]),
                ("model", &["identity", "node"]),
            ])?;
            to(other, "an owner").map(Some)
        }
    }
}

// ---- rows -----------------------------------------------------------------

const APPLICATION_MEMBERS: [&str; 5] = [
    "application",
    "occurrence",
    "source_map_entry",
    "node_key",
    "location",
];
const FACT_MEMBERS: [&str; 9] = [
    "application",
    "checked_application",
    "occurrence",
    "source_map_entry",
    "structural_key",
    "structural_node",
    "owner",
    "value_type",
    "fact",
];
const UNIT_MEMBERS: [&str; 5] = [
    "structural_node",
    "source_authority",
    "source_identity",
    "qualified_declaration",
    "unit_id",
];

fn source_map_entry(value: &CheckedSourceMapEntry) -> Result<Json, Bad> {
    if value.regions.is_empty() {
        return malformed("a source map entry without regions");
    }
    of(value)
}

fn source_map_entry_from(json: &Json) -> Result<CheckedSourceMapEntry, Bad> {
    let entry: CheckedSourceMapEntry = to(json, "a source map entry")?;
    if entry.regions.is_empty() {
        return malformed("a source map entry without regions");
    }
    Ok(entry)
}

impl ReadEqualityRows {
    /// The rows of the in-process unit, for a package it was emitted as.
    pub fn of_rows(
        package: &CheckedPackageV2,
        applications: Vec<SelectedEqualityApplicationRow>,
        facts: Vec<SelectedEqualityFactRow>,
        source_units: Vec<SelectedSourceUnitRow>,
    ) -> Self {
        Self {
            package: package.name().to_owned(),
            applications,
            facts,
            source_units,
        }
    }

    /// The package the rows were produced for.
    pub fn package_name(&self) -> &str {
        &self.package
    }

    /// The equality application rows, in file order.
    pub fn applications(&self) -> &[SelectedEqualityApplicationRow] {
        &self.applications
    }

    /// The equality fact rows, in file order.
    pub fn facts(&self) -> &[SelectedEqualityFactRow] {
        &self.facts
    }

    /// The selected source-unit rows, in file order.
    pub fn source_units(&self) -> &[SelectedSourceUnitRow] {
        &self.source_units
    }

    /// The admitted equality decision of `application`, read through IR's
    /// `admitted_equality_bounded` from these rows (FR-533 "Equality slots").
    ///
    /// # Errors
    ///
    /// [`EqualityWitnessRefusal::Foreign`] for rows of another package,
    /// [`EqualityWitnessRefusal::Unknown`] for an application the rows do not
    /// join or IR does not admit.
    fn decision_impl(
        &self,
        package: &CheckedPackageV2,
        application: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        LeasedEqualityDecision,
        EqualityDecisionFailure,
    > {
        bounds.poll().map_err(EqualityDecisionFailure::Stopped)?;
        if self.package != package.name() {
            return Err(EqualityDecisionFailure::Witness(
                EqualityWitnessRefusal::Foreign,
            ));
        }
        let mut occurrence = None;
        for row in &self.applications {
            bounds.poll().map_err(EqualityDecisionFailure::Stopped)?;
            if &row.application == application {
                occurrence = Some(&row.occurrence);
                break;
            }
        }
        let occurrence = occurrence.ok_or(EqualityDecisionFailure::Witness(
            EqualityWitnessRefusal::Unknown,
        ))?;
        package
            .admitted_equality_bounded(
                application,
                occurrence,
                &self.applications,
                &self.facts,
                &self.source_units,
                bounds,
                storage,
            )
            .map_err(|error| match error {
                AdmittedEqualityBoundedReadError::Stopped(stop) =>
                    EqualityDecisionFailure::Stopped(stop),
                AdmittedEqualityBoundedReadError::Refused(_) =>
                    EqualityDecisionFailure::Witness(EqualityWitnessRefusal::Unknown)
            })
    }

    #[cfg(not(feature = "test-support"))]
    pub(crate) fn decision(
        &self,
        package: &CheckedPackageV2,
        application: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        LeasedEqualityDecision,
        EqualityDecisionFailure,
    > {
        self.decision_impl(package, application, bounds, storage)
    }

    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub fn decision(
        &self,
        package: &CheckedPackageV2,
        application: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        LeasedEqualityDecision,
        EqualityDecisionFailure,
    > {
        self.decision_impl(package, application, bounds, storage)
    }

    /// Whether these rows were produced for `package` (FR-531-AC-16).
    pub fn is_foreign_to(&self, package: &CheckedPackageV2) -> bool {
        self.package != package.name()
    }

    /// The equality file of these rows (FR-531 "The equality file"): one JSON
    /// object, pretty-printed with two-space indent, members in the documented
    /// order, UTF-8, ending in one newline, byte-identical for equal inputs.
    ///
    /// # Errors
    ///
    /// [`EqualityFileRefusal::Malformed`] for a key the package does not name,
    /// a compound unit in a source unit row, or a value type outside the
    /// file's vocabulary; [`EqualityFileRefusal::Stopped`] when the caller's
    /// bounds stop the write.
    pub fn to_bytes(
        &self,
        package: &CheckedPackageV2,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<u8>, EqualityFileRefusal> {
        let joins = Joins::of_package(package, bounds, storage)?;
        self.encode(&joins)
    }

    fn encode(&self, joins: &Joins<'_>) -> Result<Vec<u8>, EqualityFileRefusal> {
        let refuse = |bad: Bad| match bad {
            Bad::Malformed(detail) => EqualityFileRefusal::Malformed { detail },
            Bad::Unjoined => EqualityFileRefusal::Malformed {
                detail: "a node the package does not name".to_owned(),
            },
            Bad::Stopped(stop) => EqualityFileRefusal::Stopped(stop),
        };
        let applications = self
            .applications
            .iter()
            .map(|row| {
                Ok(object(vec![
                    ("application", of(&row.application)?),
                    ("occurrence", of(&row.occurrence)?),
                    ("source_map_entry", source_map_entry(&row.source_map_entry)?),
                    ("node_key", joins.node_id(&row.node_key)?),
                    ("location", location(joins, &row.location)?),
                ]))
            })
            .collect::<Result<Vec<_>, Bad>>()
            .map_err(refuse)?;
        let facts = self
            .facts
            .iter()
            .map(|row| {
                Ok(object(vec![
                    ("application", joins.node_id(&row.application)?),
                    ("checked_application", of(&row.checked_application)?),
                    ("occurrence", of(&row.occurrence)?),
                    ("source_map_entry", source_map_entry(&row.source_map_entry)?),
                    ("structural_key", joins.node_id(&row.structural_key)?),
                    ("structural_node", of(&row.structural_node)?),
                    ("owner", of(&row.owner)?),
                    (
                        "value_type",
                        row.value_type
                            .as_ref()
                            .map_or(Ok(Json::Null), |ty| value_type(joins, ty))?,
                    ),
                    ("fact", fact(joins, &row.fact)?),
                ]))
            })
            .collect::<Result<Vec<_>, Bad>>()
            .map_err(refuse)?;
        let source_units = self
            .source_units
            .iter()
            .map(|row| {
                Ok(object(vec![
                    ("structural_node", of(&row.structural_node)?),
                    ("source_authority", text(&*row.source_authority)),
                    ("source_identity", text(&*row.source_identity)),
                    (
                        "qualified_declaration",
                        Json::Array(
                            row.qualified_declaration
                                .iter()
                                .map(|segment| text(&**segment))
                                .collect(),
                        ),
                    ),
                    ("unit_id", unit_id(joins, &row.unit_id, false)?),
                ]))
            })
            .collect::<Result<Vec<_>, Bad>>()
            .map_err(refuse)?;
        let file = object(vec![
            ("format", text(EQUALITY_FORMAT)),
            ("applications", Json::Array(applications)),
            ("facts", Json::Array(facts)),
            ("source_units", Json::Array(source_units)),
        ]);
        let mut bytes =
            serde_json::to_vec_pretty(&file).map_err(|e| EqualityFileRefusal::Malformed {
                detail: e.to_string(),
            })?;
        bytes.push(b'\n');
        Ok(bytes)
    }

    /// Read `equality_json`, joining its rows to `package`.
    ///
    /// The rows grant no authority beyond what IR's `admitted_equality`
    /// validates when a decision is read. A refusal returns no rows.
    ///
    /// # Errors
    ///
    /// [`EqualityFileRefusal`]; [`EqualityFileRefusal::Stopped`] when the
    /// caller's bounds stop the read.
    pub fn read(
        equality_json: &[u8],
        package: &CheckedPackageV2,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, EqualityFileRefusal> {
        let joins = Joins::of_package(package, bounds, storage)?;
        Self::decode(equality_json, package.name(), &joins)
    }

    #[ix_trace_rs::string_edge]

    fn decode(
        equality_json: &[u8],
        package: &str,
        joins: &Joins<'_>,
    ) -> Result<Self, EqualityFileRefusal> {
        let file: Json =
            serde_json::from_slice(equality_json).map_err(|e| EqualityFileRefusal::Malformed {
                detail: e.to_string(),
            })?;
        let bad = |bad: Bad, member: &'static str, index: usize| match bad {
            Bad::Malformed(detail) => EqualityFileRefusal::Malformed {
                detail: format!("`{member}` row {index}: {detail}"),
            },
            Bad::Unjoined => EqualityFileRefusal::Unjoined { member, index },
            Bad::Stopped(stop) => EqualityFileRefusal::Stopped(stop),
        };
        let top = file
            .members(&["format", "applications", "facts", "source_units"])
            .map_err(|b| bad(b, "file", 0))?;
        let format = top[0].text().map_err(|b| bad(b, "format", 0))?;
        if format != EQUALITY_FORMAT {
            return Err(EqualityFileRefusal::Format(format.to_owned()));
        }
        let rows = |json: &Json, member: &'static str| -> Result<Vec<Json>, EqualityFileRefusal> {
            json.array()
                .map(<[Json]>::to_vec)
                .map_err(|b| bad(b, member, 0))
        };
        let mut applications = Vec::new();
        for (index, row) in rows(top[1], "applications")?.iter().enumerate() {
            let parse = || -> Result<SelectedEqualityApplicationRow, Bad> {
                let m = row.members(&APPLICATION_MEMBERS)?;
                let (application, _) = joins.held(m[0])?;
                if !joins.equality.contains(&application) {
                    return Err(Bad::Unjoined);
                }
                Ok(SelectedEqualityApplicationRow::new(
                    application,
                    to(m[1], "an occurrence")?,
                    source_map_entry_from(m[2])?,
                    joins.held(m[3])?.1,
                    location_from(joins, m[4])?,
                ))
            };
            applications.push(parse().map_err(|b| bad(b, "applications", index))?);
        }
        let mut facts = Vec::new();
        for (index, row) in rows(top[2], "facts")?.iter().enumerate() {
            let parse = || -> Result<SelectedEqualityFactRow, Bad> {
                let m = row.members(&FACT_MEMBERS)?;
                let (checked_application, _) = joins.held(m[1])?;
                if !joins.equality.contains(&checked_application) {
                    return Err(Bad::Unjoined);
                }
                Ok(SelectedEqualityFactRow {
                    application: joins.held(m[0])?.1,
                    checked_application,
                    occurrence: to::<CheckedOccurrence>(m[2], "an occurrence")?,
                    source_map_entry: source_map_entry_from(m[3])?,
                    structural_key: joins.held(m[4])?.1,
                    structural_node: joins.held(m[5])?.0,
                    owner: owner_from(m[6])?,
                    value_type: match m[7] {
                        Json::Null => None,
                        other => Some(Arc::new(value_type_from(joins, other)?)),
                    },
                    fact: fact_from(joins, m[8])?,
                })
            };
            facts.push(parse().map_err(|b| bad(b, "facts", index))?);
        }
        let mut source_units = Vec::new();
        for (index, row) in rows(top[3], "source_units")?.iter().enumerate() {
            let parse = || -> Result<SelectedSourceUnitRow, Bad> {
                let m = row.members(&UNIT_MEMBERS)?;
                let segments = m[3]
                    .array()?
                    .iter()
                    .map(|segment| segment.text().map(Box::<str>::from))
                    .collect::<Result<Vec<_>, Bad>>()?;
                Ok(SelectedSourceUnitRow::new(
                    joins.held(m[0])?.0,
                    m[1].text()?,
                    m[2].text()?,
                    segments,
                    unit_from(joins, m[4], false)?,
                ))
            };
            source_units.push(parse().map_err(|b| bad(b, "source_units", index))?);
        }
        Ok(Self {
            package: package.to_owned(),
            applications,
            facts,
            source_units,
        })
    }
}

#[cfg(test)]
#[path = "equality_file/tests.rs"]
mod tests;

#[cfg(test)]
#[path = "equality_file/stack_safety.rs"]
mod stack_safety;
