// SPDX-License-Identifier: AGPL-3.0-or-later
//! Re-export the shared exact structural node-identity wire codec, plus the
//! FSL-specific borrowed projections retained for existing consumers.

pub use crate::node_identity::{
    encode_node_key, project_node_key, NodeIdentitySink, TextNodeIdentity,
};
pub use filament_exact::node_wire::*;

/// Copy a borrowed structural node identity into an owned key under the
/// caller's bounds and storage owner. Nested identities are visited iteratively;
/// temporary frames, path entries and text copies remain leased until the copy
/// is complete.
///
/// # Errors
/// The caller's cancellation, value-limit, storage or physical allocation stop.
pub fn node_key_from_view(
    view: filament_exact::NodeKeyView<'_>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::NodeKey, filament_exact::Stop> {
    use alloc::{string::String, vec::Vec};
    use filament_exact::{NodeKeyView, PathSegment, PathSegmentView, PhysicalStop, StorageLease};

    struct Frame<'a> {
        view: NodeKeyView<'a>,
        path: Vec<PathSegment>,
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
    reserve_more(&mut lease, core::mem::size_of::<Frame<'_>>())?;
    frames
        .try_reserve_exact(1)
        .map_err(|_| allocation_stop(core::mem::size_of::<Frame<'_>>()))?;
    bounds.poll()?;
    frames.push(Frame {
        view,
        path: Vec::new(),
    });

    loop {
        bounds.poll()?;
        let segment = frames
            .last_mut()
            .and_then(|frame| frame.view.path().next());
        match segment {
            Some(PathSegmentView::Text(text)) => {
                let text = copy_text(text, bounds, &mut lease)?;
                let frame = frames.last_mut().ok_or_else(capacity_stop)?;
                if frame.path.len() == frame.path.capacity() {
                    reserve_more(&mut lease, core::mem::size_of::<PathSegment>())?;
                    frame
                        .path
                        .try_reserve(1)
                        .map_err(|_| allocation_stop(core::mem::size_of::<PathSegment>()))?;
                }
                frame.path.push(PathSegment::Text(text));
            }
            Some(PathSegmentView::Node(child)) => {
                reserve_more(&mut lease, core::mem::size_of::<Frame<'_>>())?;
                frames
                    .try_reserve(1)
                    .map_err(|_| allocation_stop(core::mem::size_of::<Frame<'_>>()))?;
                frames.push(Frame {
                    view: child,
                    path: Vec::new(),
                });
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
                        if parent.path.len() == parent.path.capacity() {
                            reserve_more(&mut lease, core::mem::size_of::<PathSegment>())?;
                            parent
                                .path
                                .try_reserve(1)
                                .map_err(|_| allocation_stop(core::mem::size_of::<PathSegment>()))?;
                        }
                        parent.path.push(PathSegment::Node(key));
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
