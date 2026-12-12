// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
//! Original graph package JSON shared by object-environment and bind controls.
use serde_json::{json, Value};
pub(crate) const PACKAGE: &str = "test/graph";

pub(crate) fn identity(name: &str) -> String {
    format!("ix://{PACKAGE}/{name}")
}

fn origin(identity: &str) -> Value {
    json!({"generated": {
        "generatorIdentity": identity,
        "generatorVersion": "1.0.0",
        "inputIdentities": [identity],
    }})
}

fn field(owner: &str, name: &str, type_ref: &str, presence: &str, multiplicity: Value) -> Value {
    let field = format!("{}/{name}", identity(owner));
    json!({
        "identity": field,
        "name": name,
        "typeRef": type_ref,
        "presence": presence,
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": multiplicity,
        "origin": origin(&field),
    })
}

fn object_type(name: &str, supertypes: &[String], fields: Vec<Value>) -> Value {
    let identity = identity(name);
    json!({
        "identity": identity,
        "displayName": identity,
        "kind": {"module": PACKAGE, "name": "object_type"},
        "roles": [],
        "origin": origin(&identity),
        "constraints": [],
        "extensions": [],
        "unknownPolicy": "reject",
        "supertypes": supertypes,
        "fields": fields,
        "operations": [],
    })
}

/// The `test/graph` domain package: `Node` (`items`, `next`), `Hub`
/// specializing `Node`, `Lone` with its own supertype component, and the
/// closed population `G` over `Node` and `Lone`.
pub(crate) fn domain_document() -> Vec<u8> {
    let (digit, node, lone) = (identity("Digit"), identity("Node"), identity("Lone"));
    let bound = |keyword: &str, value: &str| {
        json!({
            "identity": format!("{digit}/constraints/{keyword}"),
            "keyword": keyword,
            "operands": {"value": value},
            "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"),
            "origin": origin(&digit),
        })
    };
    let one = json!({"lower": 1, "upper": 1, "ordered": false, "unique": true});
    let construct = |name: &str, meaning: &str| {
        json!({
            "kind": {"module": PACKAGE, "name": name},
            "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {}, "meaning": meaning},
        })
    };
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {
            "identity": identity("spec"),
            "version": "1.0.0",
            "dialect": "spec-bundle",
        },
        "package": {
            "identity": PACKAGE,
            "version": "1.0.0",
            "mappingVersions": [],
            "profileVersions": [],
        },
        "occurrences": [],
        "extensions": [],
        "constructs": [
            construct("object_type", "filament.meaning.model.object-type/v1"),
            construct("population", "filament.meaning.model.population/v1"),
            construct("value_type", "filament.meaning.model.value-type/v1"),
        ],
        "types": [
            {
                "identity": digit,
                "displayName": digit,
                "kind": {"module": PACKAGE, "name": "value_type"},
                "roles": [],
                "origin": origin(&digit),
                "extensions": [],
                "unknownPolicy": "reject",
                "scalar": "integer",
                "constraints": [bound("min", "0"), bound("max", "9")],
            },
            object_type(
                "Node",
                &[],
                vec![
                    field(
                        "Node",
                        "items",
                        &digit,
                        "required",
                        json!({"lower": 0, "upper": 3, "ordered": true, "unique": false}),
                    ),
                    field("Node", "next", &node, "optional", one.clone()),
                ],
            ),
            object_type("Hub", std::slice::from_ref(&node), vec![]),
            object_type("Lone", &[], vec![field("Lone", "n", &digit, "required", one)]),
        ],
        "populations": [{
            "identity": identity("G"),
            "displayName": identity("G"),
            "kind": {"module": PACKAGE, "name": "population"},
            "members": [node, lone],
            "extent": "closed",
            "origin": origin(&identity("G")),
        }],
    })
    .to_string()
    .into_bytes()
}
