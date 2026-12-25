// SPDX-License-Identifier: AGPL-3.0-or-later
//! Re-export the shared exact structural node-identity wire codec, plus the
//! FSL-specific borrowed projections retained for existing consumers.

pub use crate::node_identity::{
    encode_node_key, project_node_key, NodeIdentitySink, TextNodeIdentity,
};
pub use filament_exact::node_wire::*;
use ix_trace_rs::implements;

/// Copy a borrowed structural node identity into an owned key under the
/// caller's bounds and storage owner. Nested identities are visited iteratively;
/// temporary frames, path entries and text copies remain leased until the copy
/// is complete. Every growth of a frame stack or path vector leases its whole
/// capacity change, so the lease bounds the memory the copy holds.
///
/// # Errors
/// The caller's cancellation, value-limit, storage or physical allocation stop.
#[implements("FR-277-AC-4")]
pub fn node_key_from_view(
    view: filament_exact::NodeKeyView<'_>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::NodeKey, filament_exact::Stop> {
    use alloc::{string::String, vec::Vec};
    use filament_exact::{
        NodeKeyView, NodePathIter, PathSegment, PathSegmentView, PhysicalStop, StorageLease,
    };

    struct Frame<'a> {
        view: NodeKeyView<'a>,
        rest: NodePathIter<'a>,
        path: Vec<PathSegment>,
    }

    fn open(view: NodeKeyView<'_>) -> Frame<'_> {
        Frame {
            view,
            rest: view.path(),
            path: Vec::new(),
        }
    }

    fn capacity_stop() -> filament_exact::Stop {
        filament_exact::Stop::Physical(PhysicalStop::Capacity {
            requested: filament_exact::Needed::Unrepresentable,
        })
    }

    fn allocation_stop(bytes: usize) -> filament_exact::Stop {
        filament_exact::Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: bytes,
        })
    }

    fn reserve_more(lease: &mut StorageLease, bytes: usize) -> Result<(), filament_exact::Stop> {
        let more = u64::try_from(bytes).map_err(|_| capacity_stop())?;
        let total = lease.bytes().checked_add(more).ok_or_else(capacity_stop)?;
        lease.resize(total)
    }

    /// Append `item`, leasing the capacity the vector gains before it grows.
    fn push_leased<T>(
        items: &mut Vec<T>,
        item: T,
        lease: &mut StorageLease,
    ) -> Result<(), filament_exact::Stop> {
        if items.len() == items.capacity() {
            let before = items.capacity();
            let grown = before
                .checked_mul(2)
                .map_or(4, |double| double.max(4));
            let width = core::mem::size_of::<T>();
            reserve_more(lease, grown.saturating_sub(before).saturating_mul(width))?;
            items
                .try_reserve_exact(grown - before)
                .map_err(|_| allocation_stop(grown.saturating_mul(width)))?;
        }
        items.push(item);
        Ok(())
    }

    fn copy_text(
        text: &str,
        bounds: &filament_exact::Bounds,
        lease: &mut StorageLease,
    ) -> Result<String, filament_exact::Stop> {
        bounds.check(
            filament_exact::LimitKind::TextInputBytes,
            filament_exact::length_amount(text.len()),
        )?;
        reserve_more(lease, text.len())?;
        let mut copy = String::new();
        copy.try_reserve_exact(text.len())
            .map_err(|_| allocation_stop(text.len()))?;
        copy.push_str(text);
        Ok(copy)
    }

    let mut lease = storage.reserve(0)?;
    let mut frames: Vec<Frame<'_>> = Vec::new();
    bounds.poll()?;
    push_leased(&mut frames, open(view), &mut lease)?;

    loop {
        bounds.poll()?;
        let frame = frames.last_mut().ok_or_else(capacity_stop)?;
        match frame.rest.next() {
            Some(PathSegmentView::Text(text)) => {
                let text = copy_text(text, bounds, &mut lease)?;
                push_leased(&mut frame.path, PathSegment::Text(text), &mut lease)?;
            }
            Some(PathSegmentView::Node(child)) => {
                push_leased(&mut frames, open(child), &mut lease)?;
            }
            None => {
                let frame = frames.pop().ok_or_else(capacity_stop)?;
                let key = filament_exact::NodeKey::construct(
                    copy_text(frame.view.package(), bounds, &mut lease)?,
                    frame.path,
                    frame.view.ordinal(),
                    bounds,
                    storage,
                )?;
                match frames.last_mut() {
                    Some(parent) => {
                        push_leased(&mut parent.path, PathSegment::Node(key), &mut lease)?;
                    }
                    None => return Ok(key),
                }
            }
        }
    }
}

/// FSpec FR-322's `NodeId` object of a node, as a document member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WireNodeId(pub filament_exact::NodeKey);

struct NodeView<'a>(filament_exact::NodeKeyView<'a>);

struct PathView<'a>(filament_exact::NodeKeyView<'a>);

impl serde::Serialize for PathView<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut path = serializer.serialize_seq(None)?;
        for segment in self.0.path() {
            match segment {
                filament_exact::PathSegmentView::Text(text) => path.serialize_element(text)?,
                filament_exact::PathSegmentView::Node(view) => {
                    path.serialize_element(&NodeView(view))?;
                }
            }
        }
        path.end()
    }
}

impl serde::Serialize for NodeView<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut object = serializer.serialize_map(Some(3))?;
        object.serialize_entry("ordinal", &self.0.ordinal())?;
        object.serialize_entry("package", self.0.package())?;
        object.serialize_entry("path", &PathView(self.0))?;
        object.end()
    }
}

impl serde::Serialize for WireNodeId {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        NodeView(self.0.view()).serialize(serializer)
    }
}

/// `key` as its JSON object, built iteratively with its text bytes reserved
/// against `storage` while the tree is built.
///
/// # Errors
///
/// A kernel [`Stop`](filament_exact::Stop) for cancellation, a refused
/// reservation or a failed allocation.
pub fn node_key_to_json(
    key: &filament_exact::NodeKey,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<serde_json::Value, filament_exact::Stop> {
    use alloc::{string::String, vec::Vec};
    use filament_exact::{NodeKeyView, PathSegmentView, PhysicalStop, Stop};
    use serde_json::{Map, Number, Value};

    struct Frame<'a> {
        view: NodeKeyView<'a>,
        rest: filament_exact::NodePathIter<'a>,
        path: Vec<Value>,
    }

    fn open(view: NodeKeyView<'_>) -> Frame<'_> {
        Frame {
            view,
            rest: view.path(),
            path: Vec::new(),
        }
    }

    let mut lease = storage.reserve(0)?;
    let mut total = 0_usize;
    let mut text = |value: &str| -> Result<String, Stop> {
        total = total.saturating_add(value.len());
        lease.resize(filament_exact::length_amount(total))?;
        let mut owned = String::new();
        owned.try_reserve_exact(value.len()).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: value.len(),
            })
        })?;
        owned.push_str(value);
        Ok(owned)
    };

    let mut stack = alloc::vec![open(key.view())];
    loop {
        bounds.poll()?;
        let Some(top) = stack.last_mut() else {
            return Err(Stop::Physical(PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            }));
        };
        match top.rest.next() {
            Some(PathSegmentView::Text(value)) => top.path.push(Value::String(text(value)?)),
            Some(PathSegmentView::Node(view)) => stack.push(open(view)),
            None => {
                let Some(done) = stack.pop() else {
                    unreachable!("the frame was just borrowed");
                };
                let mut object = Map::new();
                object.insert(text("package")?, Value::String(text(done.view.package())?));
                object.insert(text("path")?, Value::Array(done.path));
                object.insert(
                    text("ordinal")?,
                    Value::Number(Number::from(done.view.ordinal())),
                );
                let value = Value::Object(object);
                match stack.last_mut() {
                    Some(parent) => parent.path.push(value),
                    None => return Ok(value),
                }
            }
        }
    }
}

/// Release `value` without recursing, however deeply it nests.
pub fn discard_node_json(value: serde_json::Value) {
    use serde_json::Value;
    let mut pending = alloc::vec![value];
    while let Some(next) = pending.pop() {
        match next {
            Value::Array(items) => pending.extend(items),
            Value::Object(members) => pending.extend(members.into_iter().map(|(_, member)| member)),
            Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
        }
    }
}

/// A copy of `value`, built from an explicit stack so a value of any depth
/// runs on a small native stack.
#[must_use]
#[implements("FR-356-AC-14")]
pub fn clone_node_json(value: &serde_json::Value) -> serde_json::Value {
    use alloc::vec::Vec;
    use serde_json::{Map, Value};
    /// What is left to copy: a source value, or the container to close.
    enum Task<'a> {
        Copy(&'a Value),
        CloseArray(usize),
        CloseObject(&'a Map<alloc::string::String, Value>),
    }
    let mut tasks = alloc::vec![Task::Copy(value)];
    let mut done: Vec<Value> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Copy(Value::Array(items)) => {
                tasks.push(Task::CloseArray(items.len()));
                tasks.extend(items.iter().rev().map(Task::Copy));
            }
            Task::Copy(Value::Object(members)) => {
                tasks.push(Task::CloseObject(members));
                tasks.extend(members.values().rev().map(Task::Copy));
            }
            Task::Copy(scalar) => done.push(scalar.clone()),
            Task::CloseArray(length) => {
                let items = done.split_off(done.len() - length);
                done.push(Value::Array(items));
            }
            Task::CloseObject(source) => {
                let values = done.split_off(done.len() - source.len());
                done.push(Value::Object(
                    source.keys().cloned().zip(values).collect::<Map<_, _>>(),
                ));
            }
        }
    }
    done.pop().unwrap_or(Value::Null)
}

/// A JSON value of any depth, cloned and dropped without recursion.
///
/// `Debug`, `PartialEq` and `Serialize` are serde_json's own and recurse.
/// Encode a deep value with [`crate::canonical_json::encode_value`].
#[derive(Debug, Eq, PartialEq, serde::Serialize)]
#[serde(transparent)]
pub struct OwnedJson(serde_json::Value);

impl OwnedJson {
    /// Take ownership of `value`.
    #[must_use]
    pub const fn new(value: serde_json::Value) -> Self {
        Self(value)
    }

    /// Give up ownership. The caller then releases the value without
    /// recursion, with [`discard_node_json`].
    #[must_use]
    pub fn into_json(mut self) -> serde_json::Value {
        self.0.take()
    }

    /// The owned value.
    #[must_use]
    pub const fn as_json(&self) -> &serde_json::Value {
        &self.0
    }
}

impl Clone for OwnedJson {
    #[implements("FR-356-AC-14")]
    fn clone(&self) -> Self {
        Self(clone_node_json(&self.0))
    }
}

impl Drop for OwnedJson {
    #[implements("FR-356-AC-14")]
    fn drop(&mut self) {
        discard_node_json(self.0.take());
    }
}

#[cfg(test)]
mod tests {
    use super::node_key_from_view;
    use alloc::{borrow::ToOwned, format, vec};
    use filament_exact::{
        Bounds, Cancel, NodeKey, PathSegment, PhysicalStop, Stop, StorageBudget, StorageClass,
    };
    use ix_trace_rs::trace;

    fn bounds() -> Bounds {
        Bounds::new(crate::default_value_limits(), Cancel::new())
    }

    fn leaf(storage: &StorageBudget) -> NodeKey {
        NodeKey::construct(
            "p".to_owned(),
            vec![PathSegment::Text("a".to_owned())],
            0,
            &bounds(),
            storage,
        )
        .expect("a leaf identity constructs")
    }

    /// A key whose two nested operands are one shared child, `depth` levels
    /// deep: it expands to `2^depth` leaves while sharing `depth + 1` nodes.
    fn shared_pair(depth: u32, storage: &StorageBudget) -> NodeKey {
        let mut key = leaf(storage);
        for level in 0..depth {
            key = NodeKey::construct(
                "p".to_owned(),
                vec![
                    PathSegment::Text(format!("level-{level}")),
                    PathSegment::Node(key.clone()),
                    PathSegment::Node(key),
                ],
                u64::from(level),
                &bounds(),
                storage,
            )
            .expect("a shared pair constructs");
        }
        key
    }

    #[trace("FR-277-AC-4")]
    #[test]
    fn a_copy_reproduces_the_nested_identity() {
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 24);
        let key = shared_pair(4, &storage);
        let copy = node_key_from_view(key.view(), &bounds(), &storage)
            .expect("a small identity copies within its budget");
        assert_eq!(copy, key);
        assert_eq!(copy.ordinal(), key.ordinal());
    }

    #[trace("FR-277-AC-4")]
    #[test]
    fn a_copy_of_a_heavily_shared_identity_stops_at_the_storage_budget() {
        let build = StorageBudget::new(StorageClass::Builder, 1 << 24);
        let key = shared_pair(24, &build);
        let budget = 1 << 20;
        let storage = StorageBudget::new(StorageClass::Builder, budget);
        let copy = node_key_from_view(key.view(), &bounds(), &storage);
        assert!(
            matches!(
                copy,
                Err(Stop::Physical(PhysicalStop::WorkspaceLimit { .. }))
            ),
            "the expanded copy is denied by its storage bound"
        );
        assert_eq!(storage.live(), 0, "a denied copy leaves nothing leased");
    }
}
