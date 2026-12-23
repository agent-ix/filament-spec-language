// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-322 "Operand index segments" for an analyze result: a document
//! outside the package writes each operand of a node id as the index segment
//! `{"node": i}` naming `semantic_graph.nodes[i]`. FR-412's
//! `CertificateIdentity` names its owning `model`, and its `node_id` stays the
//! structural id with every operand nested (FSpec `CertificateNodeId`).
//!
//! The engines build a certificate, a counterexample and a locus with the
//! structural node id of each node, every operand a nested id. [`hold`]
//! rewrites each node identity against the one graph
//! the item names: the request's own package, or the dependency its `package`
//! member names; a `composition` item writes the ids of a component slot in the
//! component's graph. A node id's own `package` member names its owner and never
//! picks a graph (FSpec FR-322 "Scope"). A reader of the result resolves the
//! form back with [`WireGraph::structural_value`].

use std::collections::{BTreeMap, BTreeSet};

use fsl_package_base::wire_id::{
    certificate_identity, foreign_id_container, key_subject_package, WireGraph,
};
use fsl_semantics::check::ComponentPackages;
use ix_trace_rs::implements;
use serde_json::Value;

use crate::analyze::GraphUnavailable;

/// Why an item could not be written in the document-held form.
#[derive(Debug, thiserror::Error)]
pub enum HeldIdentityError {
    /// A node id is no structural key, or names an operand that is no node of
    /// the graph the item is written against.
    #[error("a node id of the result has no place in its package graph: {0}")]
    NotInGraph(String),
    /// The item holds node ids and its package has no graph to write them
    /// against.
    #[error("the item holds node ids and its package has no graph: {0:?}")]
    NoGraph(GraphUnavailable),
    /// Bounded node-key decoding stopped in the caller's route context.
    #[error("held identity decoding stopped: {0:?}")]
    Stopped(filament_exact::Stop),
}

/// Whether `value` is a FR-412 `{node_id, model, ordinal}` identity.
fn is_certificate_identity(value: &Value) -> bool {
    value.as_object().is_some_and(certificate_identity)
}

/// Whether `value` holds a node id with a nested operand id outside a
/// certificate identity, or an identity whose `model` is null.
pub(super) fn needs_hold(value: &Value) -> bool {
    let mut pending = vec![value];
    while let Some(current) = pending.pop() {
        if let Value::Object(object) = current {
            if foreign_id_container(object) {
                continue;
            }
        }
        if is_certificate_identity(current) {
            if current["model"].is_null() {
                return true;
            }
            continue;
        }
        let nested = current
            .get("path")
            .and_then(Value::as_array)
            .is_some_and(|path| path.iter().any(|segment| segment.get("package").is_some()));
        if nested {
            return true;
        }
        match current {
            Value::Object(object) => pending.extend(object.values()),
            Value::Array(items) => pending.extend(items.iter()),
            _ => {}
        }
    }
    false
}

/// Refuse only ids that depend on an unavailable declaration of their graph.
#[implements("FR-621-AC-31")]
pub(super) fn ensure_available(
    value: &Value,
    unavailable: &BTreeMap<filament_exact::NodeKey, GraphUnavailable>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<(), HeldIdentityError> {
    if unavailable.is_empty() {
        return Ok(());
    }
    let mut pending = vec![value];
    let mut seen = BTreeSet::new();
    while let Some(current) = pending.pop() {
        if let Value::Object(object) = current {
            if foreign_id_container(object) || certificate_identity(object) {
                continue;
            }
            if object.len() == 3
                && object.contains_key("package")
                && object.contains_key("path")
                && object.contains_key("ordinal")
            {
                let key = fsl_foundation::node_wire::node_key_from_json(current, bounds, storage)
                    .map_err(HeldIdentityError::Stopped)?;
                if seen.insert(key.clone()) {
                    if let Some(cause) = unavailable.get(&key) {
                        return Err(HeldIdentityError::NoGraph(cause.clone()));
                    }
                }
            }
            pending.extend(object.values());
        } else if let Value::Array(items) = current {
            pending.extend(items);
        }
    }
    Ok(())
}

/// The graphs a `composition` item's component ids resolve against (FSpec
/// FR-322 "Scope").
pub(super) struct ComponentScope<'a> {
    /// The package of each `components` entry by name, and of the component
    /// of each guarantee clause.
    pub components: &'a ComponentPackages,
    /// The owning declaration's assumption vector per component guarantee.
    pub assumptions: Vec<Vec<usize>>,
    /// The graph of each admitted dependency package, by identity.
    pub graphs: &'a BTreeMap<String, Result<WireGraph, GraphUnavailable>>,
    /// Availability in each original graph, when emission did not complete.
    pub unavailable:
        Option<&'a BTreeMap<Option<String>, BTreeMap<filament_exact::NodeKey, GraphUnavailable>>>,
}

impl ComponentScope<'_> {
    /// The graph of component package `package`, which must be a `components`
    /// entry's package.
    fn graph(&self, package: &str) -> Result<&WireGraph, HeldIdentityError> {
        if !self.components.holds_package(package) {
            return Err(HeldIdentityError::NotInGraph(format!(
                "{package} is the package of no component of the composition"
            )));
        }
        match self.graphs.get(package) {
            Some(Ok(graph)) => Ok(graph),
            Some(Err(cause)) => Err(HeldIdentityError::NoGraph(cause.clone())),
            None => Err(HeldIdentityError::NoGraph(GraphUnavailable::NotEmitted)),
        }
    }
}

/// Write every node id under `value` in the document-held form of `graph`,
/// except each certificate identity's `node_id`, which stays structural, and
/// fill each identity's null `model` with `model`.
///
/// `composition` is the scope of an item whose `request.kind` is
/// `composition` and that has no `package` member: each `component-guarantee`
/// key of its `premises` is written against the graph of the package its
/// subject identity carries, and each `interface-mismatch` `interface`
/// against the graph of the package of its `component` (FSpec FR-322
/// "Scope"). Every other id is written against `graph`.
///
/// # Errors
///
/// [`HeldIdentityError::NotInGraph`] for an id that has no held form.
#[implements("FR-621-AC-16", "FR-621-AC-17", "FR-621-AC-31")]
pub(super) fn hold(
    value: &Value,
    graph: &WireGraph,
    composition: Option<&ComponentScope<'_>>,
    model: Option<&str>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Value, HeldIdentityError> {
    let mut held = match composition {
        None => rewrite_identities(value, graph, true, bounds, storage)?,
        Some(scope) => hold_composition(value, graph, scope, bounds, storage)?,
    };
    complete_identity_models(&mut held, model);
    Ok(held)
}

/// Rewrite node identities with the route's bounds and storage owner.
/// Structural ids are decoded directly; already document-held ids are first
/// resolved through the graph. Certificate identities and foreign references
/// retain their existing wire forms.
fn rewrite_identities(
    value: &Value,
    graph: &WireGraph,
    to_document: bool,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Value, HeldIdentityError> {
    let mut rewritten = value.clone();
    let mut pending = vec![&mut rewritten];
    while let Some(current) = pending.pop() {
        if current
            .as_object()
            .is_some_and(|object| foreign_id_container(object) || certificate_identity(object))
        {
            continue;
        }
        let is_id = current.as_object().is_some_and(|object| {
            object.len() == 3
                && object.contains_key("package")
                && object.contains_key("path")
                && object.contains_key("ordinal")
        });
        if is_id {
            // A nested operand id also has a `package` member, so a dependency
            // position is matched by its exact shape.
            let has_dependency_position = current["path"].as_array().is_some_and(|path| {
                path.iter().any(|segment| {
                    segment.as_object().is_some_and(|object| {
                        object.len() == 2
                            && object.contains_key("node")
                            && object.contains_key("package")
                    })
                })
            });
            if to_document && has_dependency_position {
                continue;
            }
            let key = if to_document
                && !current["path"].as_array().is_some_and(|path| {
                    path.iter().any(|segment| {
                        segment
                            .as_object()
                            .is_some_and(|object| object.len() == 1 && object.contains_key("node"))
                    })
                }) {
                fsl_foundation::node_wire::node_key_from_json(current, bounds, storage)
                    .map_err(HeldIdentityError::Stopped)?
            } else {
                graph
                    .key_of_value(current, bounds, storage)
                    .map_err(|error| match error {
                        fsl_package_base::wire_id::WireGraphError::Materialization(
                            fsl_package_base::wire_id::StructuralKeyMaterializationError::Stopped {
                                stop,
                                ..
                            },
                        )
                        | fsl_package_base::wire_id::WireGraphError::Materialization(
                            fsl_package_base::wire_id::StructuralKeyMaterializationError::Wire(
                                fsl_package_base::wire_id::WireIdError::Stopped(stop),
                            ),
                        ) => HeldIdentityError::Stopped(stop),
                        fsl_package_base::wire_id::WireGraphError::Preparation(
                            fsl_package_base::wire_id::WireGraphPreparationError::Stopped(stop),
                        ) => HeldIdentityError::Stopped(stop),
                        other => HeldIdentityError::NotInGraph(other.to_string()),
                    })?
            };
            *current = if to_document {
                graph
                    .wire_value(&key)
                    .map_err(|error| HeldIdentityError::NotInGraph(error.to_string()))?
            } else {
                fsl_foundation::node_wire::node_key_to_json(&key, bounds, storage)
                    .map_err(HeldIdentityError::Stopped)?
            };
            continue;
        }
        match current {
            Value::Object(object) => pending.extend(object.values_mut()),
            Value::Array(items) => pending.extend(items.iter_mut()),
            _ => {}
        }
    }
    Ok(rewritten)
}

/// Resolve document-held identities to their structural form under the
/// caller's bounds and storage owner.
pub(super) fn structuralize(
    value: &Value,
    graph: &WireGraph,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Value, HeldIdentityError> {
    rewrite_identities(value, graph, false, bounds, storage)
}

/// Fill certificate owner names independently of document-held operand ids.
#[implements("FR-621-AC-16", "FR-621-AC-31")]
pub(super) fn complete_identity_models(value: &mut Value, model: Option<&str>) {
    if let Some(model) = model {
        let mut pending = vec![value];
        while let Some(current) = pending.pop() {
            if is_certificate_identity(current) && current["model"].is_null() {
                current["model"] = Value::String(model.to_owned());
            }
            match current {
                Value::Object(object) => pending.extend(object.values_mut()),
                Value::Array(items) => pending.extend(items.iter_mut()),
                _ => {}
            }
        }
    }
}

/// The RFC 6901 pointers, in `value`, of the ids a composition item writes
/// against a component graph, each with the package of that graph.
#[ix_trace_rs::string_edge]
fn component_slots(
    value: &Value,
    scope: &ComponentScope<'_>,
) -> Result<Vec<(String, String, bool)>, HeldIdentityError> {
    let mut slots = Vec::new();
    if let Some(premises) = value["request"]["premises"].as_array() {
        for (at, premise) in premises.iter().enumerate() {
            let Some(key) = premise.get("key") else {
                continue;
            };
            if premise["role"] != "component-guarantee" {
                continue;
            }
            let package = key_subject_package(key).ok_or_else(|| {
                HeldIdentityError::NotInGraph(format!("premise {at} carries no subject identity"))
            })?;
            slots.push((
                format!("/request/premises/{at}/key"),
                package.to_owned(),
                true,
            ));
        }
    }
    let mut pending = vec![(String::new(), value)];
    while let Some((pointer, current)) = pending.pop() {
        match current {
            Value::Object(members) => {
                if members.get("type").and_then(Value::as_str) == Some("interface-mismatch")
                    && members.contains_key("interface")
                {
                    let component = members.get("component").and_then(Value::as_str);
                    let package = component
                        .and_then(|name| scope.components.of_component(name))
                        .ok_or_else(|| {
                            HeldIdentityError::NotInGraph(format!(
                                "an interface-mismatch names no component: {component:?}"
                            ))
                        })?;
                    slots.push((format!("{pointer}/interface"), package.to_owned(), false));
                }
                for (name, member) in members {
                    let name = name.replace('~', "~0").replace('/', "~1");
                    pending.push((format!("{pointer}/{name}"), member));
                }
            }
            Value::Array(items) => {
                for (at, item) in items.iter().enumerate() {
                    pending.push((format!("{pointer}/{at}"), item));
                }
            }
            _ => {}
        }
    }
    Ok(slots)
}

/// [`hold`] for a composition item: the ids of a component slot are held in
/// the component's graph, every other id in `graph`.
#[implements("FR-621-AC-17", "FR-621-AC-31", "FR-1044-AC-15")]
fn hold_composition(
    value: &Value,
    graph: &WireGraph,
    scope: &ComponentScope<'_>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Value, HeldIdentityError> {
    let slots = component_slots(value, scope)?;
    let mut rest = value.clone();
    let discharged = take_discharged_keys(&mut rest);
    let mut taken = Vec::with_capacity(slots.len());
    for (pointer, package, key) in slots {
        let Some(slot) = rest.pointer_mut(&pointer) else {
            continue;
        };
        taken.push((pointer, package, key, slot.take()));
    }
    let mut held = rewrite_identities(&rest, graph, true, bounds, storage)?;
    let mut assumed = scope.assumptions.iter();
    for (pointer, package, key, id) in taken {
        let graph = scope.graph(&package)?;
        if let Some(unavailable) = scope
            .unavailable
            .and_then(|all| all.get(&Some(package.clone())))
        {
            ensure_available(&id, unavailable, bounds, storage)?;
        }
        let written = if key {
            let expected = assumed.next().ok_or_else(|| {
                HeldIdentityError::NotInGraph(
                    "a component guarantee has no derived assumption vector".to_owned(),
                )
            })?;
            let mut key = id;
            fsl_package_base::wire_id::check_component_key_package(Some(package.as_str()), &key)
                .map_err(|error| HeldIdentityError::NotInGraph(error.to_string()))?;
            if let Some(object) = key.as_object_mut() {
                let expected: Vec<Value> = expected.iter().map(|slot| (*slot).into()).collect();
                if object.get("assumptions") != Some(&Value::Array(expected)) {
                    return Err(HeldIdentityError::NotInGraph(
                        "a component guarantee carries different assumption slots".to_owned(),
                    ));
                }
            }
            fsl_package_base::wire_id::component_key_held_bounded(
                graph, &key, expected, bounds, storage,
            )
            .map_err(|error| match error {
                fsl_package_base::wire_id::BoundedWireGraphError::Stop(stop) => {
                    HeldIdentityError::Stopped(stop)
                }
                fsl_package_base::wire_id::BoundedWireGraphError::Graph(error) => {
                    HeldIdentityError::NotInGraph(error.to_string())
                }
            })
        } else {
            rewrite_identities(&id, graph, true, bounds, storage)
        };
        let written = written?;
        if let Some(slot) = held.pointer_mut(&pointer) {
            *slot = written;
        }
    }
    for (entry, slot) in discharged {
        let key = held
            .pointer(&format!("/request/premises/{slot}/key"))
            .cloned()
            .ok_or_else(|| {
                HeldIdentityError::NotInGraph(format!("a discharge names no premise slot {slot}"))
            })?;
        if let Some(written) =
            held.pointer_mut(&format!("/discharge/discharges/{entry}/premise/key"))
        {
            *written = key;
        }
    }
    Ok(held)
}

/// Take the slot key of each `discharge` entry's `premise` out of `value`,
/// returning each entry's position and slot. The key is the composition's
/// own slot key, so it is written as that slot's held key.
#[implements("FR-1044-AC-18", "FR-621-AC-17")]
fn take_discharged_keys(value: &mut Value) -> Vec<(usize, usize)> {
    let Some(entries) = value
        .pointer_mut("/discharge/discharges")
        .and_then(Value::as_array_mut)
    else {
        return Vec::new();
    };
    let mut discharged = Vec::new();
    for (at, entry) in entries.iter_mut().enumerate() {
        let slot = entry
            .get("slot")
            .and_then(Value::as_u64)
            .and_then(|slot| usize::try_from(slot).ok());
        if let (Some(slot), Some(key)) = (slot, entry.pointer_mut("/premise/key")) {
            *key = Value::Null;
            discharged.push((at, slot));
        }
    }
    discharged
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::json;

    fn graph(package: &str) -> WireGraph {
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        WireGraph::of_package_value(
            &json!({"semantic_graph": {"nodes": [
                {"node_id": {"package": package, "path": ["leaf"], "ordinal": 0}},
                {"node_id": {"package": package, "path": ["wrap"], "ordinal": 0}}
            ]}}),
            exec.bounds(),
            exec.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
    }

    fn id(package: &str, operand_package: &str, leaf: &str) -> Value {
        json!({"package": package, "ordinal": 0, "path": [
            "application",
            {"package": operand_package, "path": [leaf], "ordinal": 0}
        ]})
    }

    fn graphs() -> BTreeMap<String, Result<WireGraph, GraphUnavailable>> {
        BTreeMap::from([("test/part-b".to_owned(), Ok(graph("test/part-b")))])
    }

    fn components() -> ComponentPackages {
        ComponentPackages::new(
            BTreeMap::from([("B".to_owned(), "test/part-b".to_owned())]),
            BTreeMap::new(),
        )
    }

    fn item() -> Value {
        json!({"request": {"kind": "composition", "premises": [{
            "role": "component-guarantee",
            "key": {"component_package": "test/part-b",
                "assumptions": [],
                "claim": {"node": id("test/part-b", "test/part-b", "wrap")},
                "temporal": {"subject": {"identity": "test/part-b using test/m"}}}}]}})
    }

    /// FR-621-AC-17: a component-guarantee key is held in the component's
    /// graph, an own id in the request's graph.
    #[trace("TC-3154", "FR-621-AC-17")]
    #[test]
    fn a_component_key_is_held_in_the_component_graph() {
        let context = fsl_replay_base::test_support::FixtureContext::new();
        let components = components();
        let graphs = graphs();
        let scope = ComponentScope {
            components: &components,
            assumptions: vec![vec![]],
            graphs: &graphs,
            unavailable: None,
        };
        let mut value = item();
        value["claim"] = id("own", "own", "leaf");
        let held = hold(
            &value,
            &graph("own"),
            Some(&scope),
            None,
            context.bounds(),
            context.storage(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        assert_eq!(
            held["request"]["premises"][0]["key"]["claim"]["node"]["path"][1],
            json!({"node": 1})
        );
        assert_eq!(held["claim"]["path"][1], json!({"node": 0}));
    }

    /// FR-621-AC-16: a nested operand id is written as its index segment,
    /// while an id naming a dependency position stays as written.
    #[trace("FR-621-AC-16")]
    #[test]
    fn a_nested_operand_is_not_taken_for_a_dependency_position() {
        let context = fsl_replay_base::test_support::FixtureContext::new();
        let dependency = json!({"package": "own", "ordinal": 0, "path": [
            "application", {"package": "test/part-b", "node": 0}]});
        let value = json!({
            "nested": id("own", "own", "leaf"),
            "dependency": dependency});
        let held = hold(
            &value,
            &graph("own"),
            None,
            None,
            context.bounds(),
            context.storage(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        assert_eq!(held["nested"]["path"][1], json!({"node": 0}));
        assert_eq!(held["dependency"], dependency);
    }

    /// FR-621-AC-16, FSpec FR-412-AC-34: a certificate identity keeps its
    /// structural `node_id` and takes the owning model, while every other id
    /// of the item is held.
    #[trace("TC-3154", "FR-621-AC-16")]
    #[test]
    fn a_certificate_identity_stays_structural() {
        let context = fsl_replay_base::test_support::FixtureContext::new();
        let structural = id("own", "own", "leaf");
        let identity = json!({"node_id": structural, "model": null, "ordinal": 0});
        let value = json!({
            "request": {"claim": {"node": structural}},
            "certificate": {"identity": identity, "document": {"identity": identity}}});
        let held = hold(
            &value,
            &graph("own"),
            None,
            Some("test/m"),
            context.bounds(),
            context.storage(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        assert_eq!(
            held["request"]["claim"]["node"]["path"][1],
            json!({"node": 0})
        );
        let written = json!({"node_id": structural, "model": "test/m", "ordinal": 0});
        assert_eq!(held["certificate"]["identity"], written);
        assert_eq!(held["certificate"]["document"]["identity"], written);
    }

    #[trace("FR-621-AC-16", "FR-621-AC-31")]
    #[test]
    fn a_certificate_owner_is_completed_without_a_graph() {
        let structural = id("own", "own", "leaf");
        let mut value = json!({"certificate": {"identity": {
            "node_id": structural, "model": null, "ordinal": 0}}});
        complete_identity_models(&mut value, Some("test/m"));
        assert!(!needs_hold(&value), "certificate ids stay structural");
        assert_eq!(value["certificate"]["identity"]["node_id"], structural);
        assert_eq!(value["certificate"]["identity"]["model"], "test/m");
    }

    #[trace("FR-621-AC-31")]
    #[test]
    fn unavailable_declarations_only_stop_items_whose_ids_depend_on_them() {
        let context = fsl_replay_base::test_support::FixtureContext::new();
        let graph = graph("own");
        let unavailable = BTreeMap::from([(graph.keys()[0].clone(), GraphUnavailable::NotEmitted)]);
        match ensure_available(
            &id("own", "own", "leaf"),
            &unavailable,
            context.bounds(),
            context.storage(),
        ) {
            Err(HeldIdentityError::NoGraph(GraphUnavailable::NotEmitted)) => {}
            Err(other) => std::panic::panic_any(other),
            Ok(()) => panic!("the unavailable leaf requires its graph"),
        }
        ensure_available(
            &id("own", "own", "wrap"),
            &unavailable,
            context.bounds(),
            context.storage(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        ensure_available(
            &json!({"node_id": id("own", "own", "leaf"), "model": "test/m", "ordinal": 0}),
            &unavailable,
            context.bounds(),
            context.storage(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
    }

    /// Assumption slots are preserved without consulting a peer graph, and
    /// a vector from another declaration cannot be written as this key.
    #[trace("TC-3154", "FR-621-AC-17", "FR-530-AC-10")]
    #[test]
    fn assumption_slots_are_held_in_the_owning_declarations_context() {
        let context = fsl_replay_base::test_support::FixtureContext::new();
        let components = components();
        let graphs = graphs();
        let scope = ComponentScope {
            components: &components,
            assumptions: vec![vec![3, 7]],
            graphs: &graphs,
            unavailable: None,
        };
        let mut value = item();
        value["request"]["premises"][0]["key"]["assumptions"] = json!([3, 7]);
        let held = hold(
            &value,
            &graph("own"),
            Some(&scope),
            None,
            context.bounds(),
            context.storage(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        assert_eq!(
            held["request"]["premises"][0]["key"]["assumptions"],
            json!([3, 7])
        );
        let other = ComponentScope {
            components: &components,
            assumptions: vec![vec![3, 8]],
            graphs: &graphs,
            unavailable: None,
        };
        match hold(
            &value,
            &graph("own"),
            Some(&other),
            None,
            context.bounds(),
            context.storage(),
        ) {
            Err(HeldIdentityError::NotInGraph(_)) => {}
            Err(other) => std::panic::panic_any(other),
            Ok(_) => panic!("a foreign assumption vector has no held form"),
        }
        let none = ComponentScope {
            components: &components,
            assumptions: vec![vec![]],
            graphs: &graphs,
            unavailable: None,
        };
        match hold(
            &value,
            &graph("own"),
            Some(&none),
            None,
            context.bounds(),
            context.storage(),
        ) {
            Err(HeldIdentityError::NotInGraph(_)) => {}
            Err(other) => std::panic::panic_any(other),
            Ok(_) => panic!("an unlisted assumption slot has no held form"),
        }
    }

    /// FR-621-AC-17: an `interface-mismatch` `interface` is held in the graph
    /// of its `component`.
    #[trace("TC-3154", "FR-621-AC-17")]
    #[test]
    fn an_interface_is_held_in_its_components_graph() {
        let context = fsl_replay_base::test_support::FixtureContext::new();
        let components = components();
        let graphs = graphs();
        let scope = ComponentScope {
            components: &components,
            assumptions: vec![],
            graphs: &graphs,
            unavailable: None,
        };
        let value = json!({"counterexample": [{"type": "interface-mismatch",
            "component": "B", "interface": id("test/part-b", "test/part-b", "leaf"),
            "premise": 0, "reason": "absent"}]});
        let held = hold(
            &value,
            &graph("own"),
            Some(&scope),
            None,
            context.bounds(),
            context.storage(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        assert_eq!(
            held["counterexample"][0]["interface"]["path"][1],
            json!({"node": 0})
        );
    }

    /// FR-621-AC-17: a key of a package no component names has no held form.
    #[trace("TC-3154", "FR-621-AC-17")]
    #[test]
    fn a_key_of_no_component_has_no_held_form() {
        let context = fsl_replay_base::test_support::FixtureContext::new();
        let graphs = graphs();
        let components = ComponentPackages::default();
        let scope = ComponentScope {
            components: &components,
            assumptions: vec![],
            graphs: &graphs,
            unavailable: None,
        };
        match hold(
            &item(),
            &graph("own"),
            Some(&scope),
            None,
            context.bounds(),
            context.storage(),
        ) {
            Err(HeldIdentityError::NotInGraph(_)) => {}
            Err(other) => std::panic::panic_any(other),
            Ok(_) => panic!("a key of no component has no held form"),
        }
        assert!(key_subject_package(&item()["request"]["premises"][0]["key"]).is_some());
    }
}
