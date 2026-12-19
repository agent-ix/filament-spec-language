// SPDX-License-Identifier: AGPL-3.0-or-later
//! Re-export the shared exact structural node-identity wire codec, plus the
//! FSL-specific borrowed projections retained for existing consumers.

pub use crate::node_identity::{
    encode_node_key, project_node_key, NodeIdentitySink, TextNodeIdentity,
};
pub use filament_exact::node_wire::*;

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
        owned
            .try_reserve_exact(value.len())
            .map_err(|_| Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: value.len(),
            }))?;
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
