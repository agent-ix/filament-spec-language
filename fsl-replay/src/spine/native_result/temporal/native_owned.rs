// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native temporal identities stay in the arena until their closed envelope is read.

use core::fmt;

use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
use ix_trace_rs::implements;
use quire_canonical::{Encode, Node, NodeId, NodeRef, Sink, Writer};
use serde_json::Value;

use super::super::{NativeRunReadError, WorkingBudget};
use super::{DeclarationKeyWire, EffectiveIdRead, TemporalRecord};

enum Shown<'a> {
    Identity(&'a EffectiveIdRead),
    Owner(Option<&'a EffectiveIdRead>),
}

impl fmt::Debug for EffectiveIdRead {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, Shown::Identity(self), |node| match node {
            Shown::Identity(identity) => DebugNode::record(
                "EffectiveIdRead",
                [
                    (
                        "owner_effective_type",
                        DebugField::Node(Shown::Owner(identity.owner_effective_type.as_deref())),
                    ),
                    ("original", DebugField::Value(&identity.original)),
                ],
            ),
            Shown::Owner(None) => DebugNode::unit("None"),
            Shown::Owner(Some(owner)) => {
                DebugNode::tuple("Some", [DebugField::Node(Shown::Identity(owner))])
            }
        })
    }
}

impl Drop for EffectiveIdRead {
    #[implements("FR-356-AC-14")]
    fn drop(&mut self) {
        let mut next = self.owner_effective_type.take();
        while let Some(mut owner) = next {
            next = owner.owner_effective_type.take();
        }
    }
}

enum Position {
    Premise,
    Fairness(usize),
    Binding,
}

struct Identity {
    position: Position,
    path: String,
    decoded: Result<EffectiveIdRead, NativeRunReadError>,
}

struct Located<'a> {
    node: NodeRef<'a>,
    path: String,
}

impl Located<'_> {
    #[implements("FR-356-AC-14")]
    fn field(self, name: &str, index: usize) -> Option<Self> {
        match self.node.node() {
            Node::Object(_) => Some(Self {
                node: self.node.get(name)?,
                path: format!("{}.{name}", self.path),
            }),
            Node::Array(mut items) => Some(Self {
                node: items.nth(index)?,
                path: format!("{}[{index}]", self.path),
            }),
            _ => None,
        }
    }
}

struct Splice<'a> {
    root: NodeRef<'a>,
    identities: Vec<(NodeId, Identity)>,
}

fn reserve<T>(values: &mut Vec<T>, budget: &mut WorkingBudget) -> Result<(), NativeRunReadError> {
    if values.len() == values.capacity() {
        let capacity = values.capacity().max(2).saturating_mul(2);
        budget.charge(
            u64::try_from(capacity.saturating_mul(core::mem::size_of::<T>())).unwrap_or(u64::MAX),
        )?;
        values
            .try_reserve_exact(capacity.saturating_sub(values.len()))
            .map_err(|_| NativeRunReadError::Allocation {
                member: "disposition.temporal",
                requested: capacity,
            })?;
    }
    Ok(())
}

impl Encode for Splice<'_> {
    #[implements("FR-356-AC-14")]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), quire_canonical::Error> {
        enum Pending<'a> {
            Node(NodeRef<'a>),
            Name(&'a str),
            ObjectEnd,
            ArrayEnd,
        }
        let mut pending = Vec::new();
        writer.reserve_list(&mut pending, 1)?;
        pending.push(Pending::Node(self.root));
        while let Some(task) = pending.pop() {
            match task {
                Pending::ObjectEnd => writer.end_object()?,
                Pending::ArrayEnd => writer.end_array()?,
                Pending::Name(name) => writer.name(name)?,
                Pending::Node(node) => {
                    if let Ok(index) = self
                        .identities
                        .binary_search_by_key(&node.id(), |(id, _)| *id)
                    {
                        let identity = &self.identities[index].1;
                        if identity.decoded.is_err() {
                            writer.null()?;
                        } else {
                            writer.begin_object()?;
                            writer.name("original")?;
                            writer.begin_object()?;
                            writer.name("node")?;
                            writer.string("")?;
                            writer.name("package")?;
                            writer.string("")?;
                            writer.end_object()?;
                            writer.name("owner_effective_type")?;
                            writer.null()?;
                            writer.end_object()?;
                        }
                        continue;
                    }
                    match node.node() {
                        Node::Array(items) => {
                            writer.begin_array()?;
                            writer.reserve_list(&mut pending, items.len().saturating_add(1))?;
                            pending.push(Pending::ArrayEnd);
                            let mut children = Vec::new();
                            writer.reserve_list(&mut children, items.len())?;
                            children.extend(items);
                            pending.extend(children.into_iter().rev().map(Pending::Node));
                        }
                        Node::Object(members) => {
                            writer.begin_object()?;
                            writer.reserve_list(
                                &mut pending,
                                members.len().saturating_mul(2).saturating_add(1),
                            )?;
                            pending.push(Pending::ObjectEnd);
                            let mut copied = Vec::new();
                            writer.reserve_list(&mut copied, members.len())?;
                            copied.extend(members);
                            for (name, value) in copied.into_iter().rev() {
                                pending.push(Pending::Node(value));
                                pending.push(Pending::Name(name));
                            }
                        }
                        _ => node.encode_into(writer)?,
                    }
                }
            }
        }
        Ok(())
    }
}

fn malformed(
    error: serde_path_to_error::Error<serde_json::Error>,
    path: &str,
    parents: &[(Probed, &'static str)],
) -> NativeRunReadError {
    let suffix = error.path().to_string();
    let mut member = path.to_owned();
    for (_, segment) in parents {
        member.push_str(segment);
    }
    if suffix != "." {
        if !suffix.starts_with('[') {
            member.push('.');
        }
        member.push_str(&suffix);
    }
    NativeRunReadError::MalformedMember {
        member,
        source: error.into_inner(),
    }
}

type Probed = Result<EffectiveIdRead, serde_path_to_error::Error<serde_json::Error>>;

fn scalar(node: NodeRef<'_>, budget: &mut WorkingBudget) -> Result<Value, NativeRunReadError> {
    Ok(match node.node() {
        Node::Object(_) => Value::Object(serde_json::Map::new()),
        Node::Array(_) => Value::Array(vec![]),
        _ => {
            let bytes = budget.canonical(&node).map_err(|_| {
                budget.copy_failure("disposition.temporal", "cannot retain an identity member")
            })?;
            serde_json::from_slice(&bytes).map_err(|source| {
                NativeRunReadError::MalformedMember {
                    member: "disposition.temporal".into(),
                    source,
                }
            })?
        }
    })
}

fn original(node: NodeRef<'_>, budget: &mut WorkingBudget) -> Result<Value, NativeRunReadError> {
    Ok(match node.node() {
        Node::Object(members) => {
            let mut copied = serde_json::Map::new();
            for (name, value) in members {
                budget.charge(u64::try_from(name.len()).unwrap_or(u64::MAX))?;
                copied.insert(
                    name.to_owned(),
                    if matches!(name, "package" | "node") {
                        scalar(value, budget)?
                    } else {
                        Value::Null
                    },
                );
            }
            Value::Object(copied)
        }
        Node::Array(items) => Value::Array(
            items
                .take(3)
                .map(|node| scalar(node, budget))
                .collect::<Result<_, _>>()?,
        ),
        _ => scalar(node, budget)?,
    })
}

/// Probe one node with its owner set to null. A later local failure waits
/// until the original decoder would return from that owner's traversal.
fn probe<'a>(
    node: NodeRef<'a>,
    budget: &mut WorkingBudget,
) -> Result<(Value, Option<NodeRef<'a>>, bool), NativeRunReadError> {
    let mut owner = None;
    let mut error_before_owner = false;
    let value = match node.node() {
        Node::Object(members) => {
            let mut copied = serde_json::Map::new();
            for (name, value) in members {
                budget.charge(u64::try_from(name.len()).unwrap_or(u64::MAX))?;
                let value = match name {
                    "owner_effective_type" => {
                        owner = Some(value);
                        Value::Null
                    }
                    "original" => {
                        let value = original(value, budget)?;
                        if serde_json::from_value::<DeclarationKeyWire>(value.clone()).is_err() {
                            error_before_owner = true;
                        }
                        value
                    }
                    _ => {
                        error_before_owner |= name < "owner_effective_type";
                        Value::Null
                    }
                };
                copied.insert(name.to_owned(), value);
            }
            Value::Object(copied)
        }
        Node::Array(items) => {
            let mut copied = Vec::new();
            for (index, value) in items.take(3).enumerate() {
                copied.push(match index {
                    0 => {
                        owner = Some(value);
                        Value::Null
                    }
                    1 => original(value, budget)?,
                    _ => Value::Null,
                });
            }
            Value::Array(copied)
        }
        _ => scalar(node, budget)?,
    };
    Ok((value, owner, error_before_owner))
}

#[implements("FR-356-AC-14")]
fn identity(
    node: NodeRef<'_>,
    path: &str,
    budget: &mut WorkingBudget,
) -> Result<EffectiveIdRead, NativeRunReadError> {
    let mut current = node;
    let mut pending = Vec::new();
    loop {
        budget
            .charge(u64::try_from(core::mem::size_of::<EffectiveIdRead>()).unwrap_or(u64::MAX))?;
        let (value, owner, before_owner) = probe(current, budget)?;
        let local = serde_path_to_error::deserialize::<_, EffectiveIdRead>(value);
        if before_owner && local.is_err() {
            return local.map_err(|error| malformed(error, path, &pending));
        }
        if let Some(owner) = owner.filter(|owner| !matches!(owner.node(), Node::Null)) {
            reserve(&mut pending, budget)?;
            let segment = if matches!(current.node(), Node::Array(_)) {
                "[0]"
            } else {
                ".owner_effective_type"
            };
            pending.push((local, segment));
            current = owner;
            continue;
        }
        let mut decoded = local.map_err(|error| malformed(error, path, &pending))?;
        while let Some((parent, _)) = pending.pop() {
            let mut parent = parent.map_err(|error| malformed(error, path, &pending))?;
            parent.owner_effective_type = Some(Box::new(decoded));
            decoded = parent;
        }
        return Ok(decoded);
    }
}

#[implements("FR-356-AC-14")]
pub(in crate::spine::native_result) fn decode_native(
    root: NodeRef<'_>,
    budget: &mut WorkingBudget,
) -> Result<TemporalRecord, NativeRunReadError> {
    let mut identities = Vec::new();
    let mut retain =
        |node: NodeRef<'_>, position, path: String| -> Result<(), NativeRunReadError> {
            budget.charge(u64::try_from(path.len()).unwrap_or(u64::MAX))?;
            reserve(&mut identities, budget)?;
            let decoded = identity(node, &path, budget);
            identities.push((
                node.id(),
                Identity {
                    position,
                    path,
                    decoded,
                },
            ));
            Ok(())
        };
    if let Some(located) = root.get("constraint").and_then(|node| {
        Located {
            node,
            path: "disposition.temporal.constraint".into(),
        }
        .field("operation", 2)?
        .field("declaring_type", 0)
    }) {
        retain(located.node, Position::Premise, located.path)?;
    }
    if let Some(counterexample) = root.get("counterexample") {
        let locate = || Located {
            node: counterexample,
            path: "disposition.temporal.counterexample".into(),
        };
        if let Some(located) = locate().field("fairness", 6) {
            if let Node::Array(fairness) = located.node.node() {
                for (index, entry) in fairness.enumerate() {
                    let entry = Located {
                        node: entry,
                        path: format!("{}[{index}]", located.path),
                    };
                    if let Some(identity) = entry
                        .field("operation", 2)
                        .and_then(|n| n.field("declaring_type", 0))
                    {
                        retain(identity.node, Position::Fairness(index), identity.path)?;
                    }
                }
            }
        }
        if let Some(located) = locate()
            .field("over_binding", 5)
            .and_then(|n| n.field("object_type", 2))
        {
            retain(located.node, Position::Binding, located.path)?;
        }
    }
    identities.sort_unstable_by_key(|(id, _)| *id);
    let splice = Splice { root, identities };
    let bytes = budget.canonical(&splice).map_err(|_| {
        budget.copy_failure("disposition.temporal", "cannot retain temporal envelope")
    })?;
    budget.charge(u64::try_from(bytes.len()).unwrap_or(u64::MAX))?;
    let value: Value = super::super::read_typed(&bytes)?;
    let decoded = super::decode(&value);
    let mut record = match decoded {
        Ok(record) => record,
        Err(error) => {
            if let NativeRunReadError::MalformedMember { member, .. } = &error {
                for (_, identity) in splice.identities {
                    if identity.path == *member {
                        if let Err(error) = identity.decoded {
                            return Err(error);
                        }
                    }
                }
            }
            return Err(error);
        }
    };
    for (_, identity) in splice.identities {
        let value = identity.decoded?;
        match (&mut record, identity.position) {
            (TemporalRecord::MissingFairnessPremise { constraint }, Position::Premise) => {
                constraint.operation.declaring_type = value
            }
            (
                TemporalRecord::Violated { counterexample, .. }
                | TemporalRecord::Undefined { counterexample, .. },
                Position::Fairness(index),
            ) => counterexample.fairness[index].operation.declaring_type = value,
            (
                TemporalRecord::Violated { counterexample, .. }
                | TemporalRecord::Undefined { counterexample, .. },
                Position::Binding,
            ) => {
                if let Some(binding) = &mut counterexample.over_binding {
                    binding.replace_object_type(value);
                }
            }
            _ => {}
        }
    }
    Ok(record)
}

#[cfg(test)]
mod tests;
