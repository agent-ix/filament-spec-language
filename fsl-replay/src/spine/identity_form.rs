// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-650 "Identity spellings": the structural JSON spellings of a universe
//! and of a most-specific effective type, never a digest or a hex rendering.
//! One writer and one reader per identity, so a written identity reads back
//! to the identity it was written from.

use filament_exact::{
    EffectiveId, NodeKey, NodeKeyView, OriginalDeclarationKey, PathSegment, PathSegmentView,
    UniverseId, MAX_NODE_ORDINAL,
};
use fsl_foundation::diagnostic::Code;
use serde_json::{json, Map, Value as Json};

use super::run_value::{defect, defect_below, wrong_kind, wrong_kind_at, Path, ReadStop};

/// The universe as `{"package", "path", "ordinal"}`: the node id of the
/// declaration of the universe's least root type (FSpec FR-181's
/// `<node id>`).
pub fn universe_form(universe: &UniverseId) -> Json {
    node_form(universe.root_type().view())
}

/// A node id as `{"package": S, "path": [S | node id, ...], "ordinal": N}`.
///
/// Nested ids are written from an explicit heap stack, so an id of any depth
/// runs on a small native stack.
fn node_form(node: NodeKeyView<'_>) -> Json {
    struct Frame<'a> {
        node: NodeKeyView<'a>,
        segments: std::vec::IntoIter<PathSegmentView<'a>>,
        built: Vec<Json>,
    }
    impl<'a> Frame<'a> {
        fn open(node: NodeKeyView<'a>) -> Self {
            Self {
                segments: node.path().collect::<Vec<_>>().into_iter(),
                built: Vec::new(),
                node,
            }
        }
    }
    let mut stack = vec![Frame::open(node)];
    let mut done = Json::Null;
    while let Some(top) = stack.last_mut() {
        match top.segments.next() {
            Some(PathSegmentView::Text(text)) => top.built.push(Json::String(text.to_owned())),
            Some(PathSegmentView::Node(nested)) => stack.push(Frame::open(nested)),
            None => {
                let Some(frame) = stack.pop() else { break };
                let mut object = Map::new();
                object.insert("package".to_owned(), Json::from(frame.node.package()));
                object.insert("path".to_owned(), Json::Array(frame.built));
                object.insert("ordinal".to_owned(), Json::from(frame.node.ordinal()));
                let form = Json::Object(object);
                match stack.last_mut() {
                    Some(parent) => parent.built.push(form),
                    None => done = form,
                }
            }
        }
    }
    done
}

/// The effective id as `{"owner_effective_type": E | null, "original":
/// {"package", "node"}}`, `E` nested in FSpec FR-201's member structure.
pub fn effective_form(id: &EffectiveId) -> Json {
    let mut form = Json::Null;
    for original in id.owner_chain() {
        form = json!({
            "owner_effective_type": form,
            "original": {"package": original.package(), "node": original.node()},
        });
    }
    form
}

pub(crate) fn closed<'a>(
    form: &'a Json,
    members: &[&str],
    path: &Path,
) -> Result<&'a Map<String, Json>, ReadStop> {
    let Some(object) = form.as_object() else {
        return Err(wrong_kind(path));
    };
    closed_object(object, members, path)?;
    Ok(object)
}

/// `object` has exactly `members`: an extra one is `unknown-member`, a
/// missing one `missing-member`.
pub(crate) fn closed_object(
    object: &Map<String, Json>,
    members: &[&str],
    path: &Path,
) -> Result<(), ReadStop> {
    if let Some(extra) = object.keys().find(|name| !members.contains(&name.as_str())) {
        return Err(defect_below(
            Code::InvalidRuntimeInput,
            "unknown-member",
            path,
            &[extra],
        ));
    }
    if members.iter().any(|member| !object.contains_key(*member)) {
        return Err(defect(Code::InvalidRuntimeInput, "missing-member", path));
    }
    Ok(())
}

/// The universe `form` spells, at `path`.
pub(crate) fn read_universe(form: &Json, path: &mut Path) -> Result<UniverseId, ReadStop> {
    read_node(form, path).map(UniverseId::new)
}

/// The node id `form` spells, read from an explicit heap stack so an id of
/// any depth runs on a small native stack. `path` is the same position the
/// reader names in a refusal, and is restored on return.
fn read_node(form: &Json, path: &mut Path) -> Result<NodeKey, ReadStop> {
    struct Frame<'a> {
        package: String,
        ordinal: u64,
        segments: std::iter::Enumerate<std::slice::Iter<'a, Json>>,
        built: Vec<PathSegment>,
    }
    fn open<'a>(form: &'a Json, path: &Path) -> Result<Frame<'a>, ReadStop> {
        let object = closed(form, &["package", "path", "ordinal"], path)?;
        let package = match &object["package"] {
            Json::String(package) => package.clone(),
            _ => return Err(wrong_kind_at(path, "package")),
        };
        let Some(segments) = object["path"].as_array() else {
            return Err(wrong_kind_at(path, "path"));
        };
        let ordinal = match object["ordinal"].as_u64() {
            Some(ordinal) if ordinal <= MAX_NODE_ORDINAL => ordinal,
            Some(_) => {
                return Err(defect_below(
                    Code::InvalidRuntimeInput,
                    "invalid-value",
                    path,
                    &["ordinal"],
                ))
            }
            None => return Err(wrong_kind_at(path, "ordinal")),
        };
        Ok(Frame {
            package,
            ordinal,
            built: Vec::with_capacity(segments.len()),
            segments: segments.iter().enumerate(),
        })
    }

    // Segment positions pushed onto `path` and not yet popped, two names each.
    let mut pushed = 0usize;
    let outcome = 'walk: {
        let mut stack = match open(form, path) {
            Ok(frame) => vec![frame],
            Err(stop) => break 'walk Err(stop),
        };
        loop {
            let Some(top) = stack.last_mut() else {
                break 'walk Err(defect(Code::InvalidRuntimeInput, "invalid-value", path));
            };
            match top.segments.next() {
                Some((index, segment)) => {
                    let position = index.to_string();
                    path.push("path");
                    path.push(&position);
                    pushed += 2;
                    match segment {
                        Json::String(text) => {
                            top.built.push(PathSegment::Text(text.clone()));
                            path.pop();
                            path.pop();
                            pushed -= 2;
                        }
                        Json::Object(_) => match open(segment, path) {
                            Ok(frame) => stack.push(frame),
                            Err(stop) => break 'walk Err(stop),
                        },
                        _ => break 'walk Err(wrong_kind(path)),
                    }
                }
                None => {
                    let Some(frame) = stack.pop() else {
                        break 'walk Err(defect(Code::InvalidRuntimeInput, "invalid-value", path));
                    };
                    let key = match NodeKey::new(frame.package, frame.built, frame.ordinal) {
                        Ok(key) => key,
                        Err(_) => {
                            break 'walk Err(defect(
                                Code::InvalidRuntimeInput,
                                "invalid-value",
                                path,
                            ))
                        }
                    };
                    match stack.last_mut() {
                        Some(parent) => {
                            parent.built.push(PathSegment::Node(key));
                            path.pop();
                            path.pop();
                            pushed -= 2;
                        }
                        None => break 'walk Ok(key),
                    }
                }
            }
        }
    };
    for _ in 0..pushed {
        path.pop();
    }
    outcome
}

/// The effective id `form` spells, at `path`.
pub(crate) fn read_effective(form: &Json, path: &Path) -> Result<EffectiveId, ReadStop> {
    // Read from the leaf down to the root, then fold root first, so the
    // nesting depth costs no call stack.
    let mut originals = Vec::new();
    let mut here = path.clone();
    let mut current = form;
    loop {
        let object = closed(current, &["owner_effective_type", "original"], &here)?;
        let mut below = here.clone();
        below.push("original");
        let original = closed(&object["original"], &["package", "node"], &below)?;
        let (Json::String(package), Json::String(node)) = (&original["package"], &original["node"])
        else {
            return Err(wrong_kind(&below));
        };
        originals.push(OriginalDeclarationKey::new(package.clone(), node.clone()));
        match &object["owner_effective_type"] {
            Json::Null => break,
            owner @ Json::Object(_) => {
                here.push("owner_effective_type");
                current = owner;
            }
            _ => return Err(wrong_kind_at(&here, "owner_effective_type")),
        }
    }
    let mut identity: Option<EffectiveId> = None;
    for original in originals.into_iter().rev() {
        identity = Some(EffectiveId::new(identity, original));
    }
    identity.ok_or(ReadStop::Fault("effective-id-has-an-original"))
}

/// Whether `form` spells an effective id: `effective_form`'s object, never
/// its `null` of an empty chain.
pub(crate) fn is_effective_form(form: &Json) -> bool {
    !form.is_null() && read_effective(form, &Path::new()).is_ok()
}

/// A node id in the universe spelling, for a refusal that holds the node of
/// a universe.
pub fn node_key_form(node: &NodeKey) -> Json {
    node_form(node.view())
}

#[cfg(test)]
mod deep_node_tests {
    use super::*;
    use ix_trace_rs::trace;

    /// FR-356-AC-5: a node id nested 100,000 deep is written and read back
    /// on a 512 KiB stack.
    #[trace("FR-356-AC-5")]
    #[test]
    fn deep_node_id_round_trips_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut key = NodeKey::new("p", vec![PathSegment::Text("t".into())], 0)
                    .expect("the leaf id is valid");
                for _ in 0..100_000 {
                    key = NodeKey::new("p", vec![PathSegment::Node(key)], 0)
                        .expect("the nested id is valid");
                }
                let form = node_key_form(&key);
                let read = read_node(&form, &mut Path::new()).expect("the form reads back");
                assert!(read == key);
                fsl_foundation::node_wire::discard_node_json(form);
            })
            .expect("the thread starts")
            .join()
            .expect("the writer and reader do not overflow the stack");
    }
}
