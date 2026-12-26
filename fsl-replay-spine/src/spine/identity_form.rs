// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-650 "Identity spellings": the structural JSON spellings of a universe
//! and of a most-specific effective type, never a digest or a hex rendering.
//! One writer and one reader per identity, so a written identity reads back
//! to the identity it was written from.

use filament_exact::{
    Bounds, EffectiveId, NodeKey, NodeKeyView, PathSegment, PathSegmentView, Stop, StorageBudget,
    UniverseId, MAX_NODE_ORDINAL,
};
use fsl_foundation::diagnostic::Code;
use serde_json::{json, Map, Value as Json};

use super::run_value::{defect, defect_below, pair, wrong_kind, wrong_kind_at, Path, ReadStop};
use crate::identity::{exact_members, read_effective_chain, EffectiveChainError, FormDefectKind};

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
        // `json!` would serialize the whole owner chain again at each level.
        form = pair([
            ("owner_effective_type", form),
            (
                "original",
                json!({"package": original.package(), "node": original.node()}),
            ),
        ]);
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
    exact_members(object, members).map_err(|kind| form_stop(kind, path))
}

/// The universe `form` spells, at `path`, built under the caller's bounds.
/// The outer error is the stop of a bound, the cancel or storage; a
/// spelling that names no node is the inner read stop.
pub(crate) fn read_universe(
    form: &Json,
    path: &mut Path,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<UniverseId, ReadStop>, Stop> {
    match read_node(form, path, bounds, storage)? {
        Ok(root) => match UniverseId::construct(root, bounds, storage) {
            Ok(universe) => Ok(Ok(universe)),
            Err(Stop::Semantic(_)) => Ok(Err(defect(
                Code::InvalidRuntimeInput,
                "invalid-value",
                path,
            ))),
            Err(stop) => Err(stop),
        },
        Err(read) => Ok(Err(read)),
    }
}

/// The node id `form` spells, read from an explicit heap stack so an id of
/// any depth runs on a small native stack. `path` is the same position the
/// reader names in a refusal, and is restored on return.
fn read_node(
    form: &Json,
    path: &mut Path,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<NodeKey, ReadStop>, Stop> {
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
    let mut stopped = None;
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
                    let key = match NodeKey::construct(
                        frame.package,
                        frame.built,
                        frame.ordinal,
                        bounds,
                        storage,
                    ) {
                        Ok(key) => key,
                        Err(
                            stop @ (Stop::Cancelled { .. }
                            | Stop::ValueLimit { .. }
                            | Stop::Physical(_)),
                        ) => {
                            stopped = Some(stop);
                            break 'walk Err(ReadStop::Fault("stopped"));
                        }
                        Err(Stop::Semantic(_)) => {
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
    match stopped {
        Some(stop) => Err(stop),
        None => Ok(outcome),
    }
}

/// The effective id `form` spells, at `path`, built under the caller's
/// bounds. The outer error is the stop of a bound, the cancel or storage.
pub(crate) fn read_effective(
    form: &Json,
    path: &Path,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<EffectiveId, ReadStop>, Stop> {
    match read_effective_chain(form, bounds, storage) {
        Ok(id) => Ok(Ok(id)),
        Err(EffectiveChainError::Stopped(stop)) => Err(stop),
        Err(EffectiveChainError::Defect(defect)) => {
            let mut here = path.clone();
            for member in defect.at {
                here.push(member);
            }
            Ok(Err(form_stop(defect.kind, &here)))
        }
    }
}

/// The read stop of a form defect at `path`.
fn form_stop(kind: FormDefectKind<'_>, path: &Path) -> ReadStop {
    match kind {
        FormDefectKind::WrongKind => wrong_kind(path),
        FormDefectKind::UnknownMember(member) => {
            defect_below(Code::InvalidRuntimeInput, "unknown-member", path, &[member])
        }
        FormDefectKind::MissingMember => defect(Code::InvalidRuntimeInput, "missing-member", path),
        FormDefectKind::NoOriginal => ReadStop::Fault("effective-id-has-an-original"),
    }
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
                let bounds = crate::route::test_bounds();
                let exec = crate::route::route_exec(&bounds);
                let mut key = NodeKey::construct(
                    "p".to_owned(),
                    vec![PathSegment::Text("t".into())],
                    0,
                    exec.bounds(),
                    exec.storage().budget(),
                )
                .expect("the leaf id is valid");
                for _ in 0..100_000 {
                    key = NodeKey::construct(
                        "p".to_owned(),
                        vec![PathSegment::Node(key)],
                        0,
                        exec.bounds(),
                        exec.storage().budget(),
                    )
                    .expect("the nested id is valid");
                }
                let form = node_key_form(&key);
                let read = read_node(
                    &form,
                    &mut Path::new(),
                    exec.bounds(),
                    exec.storage().budget(),
                )
                .expect("the form reads back")
                .expect("the form has no defect");
                assert!(read == key);
                fsl_foundation::node_wire::discard_node_json(form);
            })
            .expect("the thread starts")
            .join()
            .expect("the writer and reader do not overflow the stack");
    }
}

#[cfg(test)]
mod effective_defect_tests {
    use super::*;

    /// The reader's defect becomes the read stop at the same code, cause and
    /// pointer, at the root and below an owner link.
    #[test]
    fn effective_id_defects_name_their_position() {
        let original = json!({"package": "p", "node": "n"});
        let leaf = json!({"owner_effective_type": null, "original": original});
        let bounds = crate::route::test_bounds();
        let exec = crate::route::route_exec(&bounds);
        for (form, cause, pointer) in [
            (json!([]), "wrong-value-kind", "/type"),
            (json!({"original": original}), "missing-member", "/type"),
            (
                json!({"owner_effective_type": null, "original": original, "zzz": 0}),
                "unknown-member",
                "/type/zzz",
            ),
            (
                json!({"owner_effective_type": null, "original": null}),
                "wrong-value-kind",
                "/type/original",
            ),
            (
                json!({"owner_effective_type": null, "original": {"package": "p"}}),
                "missing-member",
                "/type/original",
            ),
            (
                json!({"owner_effective_type": null, "original": {"package": 7, "node": "n"}}),
                "wrong-value-kind",
                "/type/original",
            ),
            (
                json!({"owner_effective_type": "bad", "original": original}),
                "wrong-value-kind",
                "/type/owner_effective_type",
            ),
            (
                json!({"owner_effective_type": {}, "original": original}),
                "missing-member",
                "/type/owner_effective_type",
            ),
            (
                json!({
                    "owner_effective_type": {"owner_effective_type": null, "original": 0},
                    "original": original,
                }),
                "wrong-value-kind",
                "/type/owner_effective_type/original",
            ),
        ] {
            let mut path = Path::new();
            path.push("type");
            let Ok(Err(ReadStop::Defect(found))) =
                read_effective(&form, &path, exec.bounds(), exec.storage().budget())
            else {
                panic!("{form} is read");
            };
            assert_eq!(found.code, Code::InvalidRuntimeInput, "{form}");
            assert_eq!(
                (found.cause, found.path.as_str()),
                (cause, pointer),
                "{form}"
            );
            assert!(!crate::test_support::is_effective_form(&form), "{form}");
        }
        assert!(crate::test_support::is_effective_form(&leaf));
        assert!(!crate::test_support::is_effective_form(&Json::Null));
        let nested = json!({"owner_effective_type": leaf, "original": original});
        let read = read_effective(
            &nested,
            &Path::new(),
            exec.bounds(),
            exec.storage().budget(),
        )
        .expect("the nested id is within bounds")
        .expect("a nested id reads");
        assert_eq!(effective_form(&read), nested);
    }
}
