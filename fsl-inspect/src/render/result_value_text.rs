// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-865 rule 4: the text spelling of a completed call's value, read from
//! the FR-120 typed canonical form the outcome JSON carries. Records, tuples,
//! unions and enums are named by their declared name, not by the declaration
//! identity text of their `name` member.

use alloc::{borrow::ToOwned, format, string::String, vec::Vec};
use filament_checked::key::DeclarationKey;
use fsl_foundation::canonical_json::encode_value;
use ix_trace_rs::implements;
use serde::Deserialize;
use serde_json::Value;

/// The `{node, package}` members of an FR-120 declaration identity text.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct NamedDeclaration {
    node: String,
    package: String,
}

/// The declared name a value's `name` member identifies: the node of its
/// declaration identity text, accepted only when the text is exactly the
/// identity the model stage writes for that declaration.
fn declared_name(identity: &Value) -> Option<String> {
    let text = identity.as_str()?;
    let named: NamedDeclaration = serde_json::from_str(text).ok()?;
    let key = DeclarationKey {
        package: named.package,
        node: named.node,
    };
    let written = fsl_semantics::model::key::declaration_identity_text(&key).ok()?;
    (written == text).then_some(key.node)
}

/// One step of the spelling: a value still to spell, or literal text.
enum Piece<'a> {
    Value(&'a Value),
    Text(String),
}

/// Push `items` separated by `, ` between `open` and `close`, in reverse so
/// the stack pops them in order.
fn push_list<'a>(
    pieces: &mut Vec<Piece<'a>>,
    open: String,
    items: Vec<Vec<Piece<'a>>>,
    close: &str,
) {
    pieces.push(Piece::Text(close.to_owned()));
    for (index, item) in items.into_iter().enumerate().rev() {
        pieces.extend(item.into_iter().rev());
        if index > 0 {
            pieces.push(Piece::Text(String::from(", ")));
        }
    }
    pieces.push(Piece::Text(open));
}

fn member<'a>(value: &'a Value, name: &str) -> Option<&'a Value> {
    value.as_object()?.get(name)
}

fn array<'a>(value: &'a Value, name: &str) -> Option<&'a Vec<Value>> {
    member(value, name)?.as_array()
}

/// The text of `value`, an FR-120 typed canonical value: a record is
/// `Name { field: value, ... }`, a tuple `Name(value, ...)`, a union member
/// `Name::member(value, ...)` (`Name::member` with no components), an enum
/// `Name::member`, an option `none` or `some(value)`, a sequence or ordered
/// set `[value, ...]`, a set or bag `{value, ...}`, a map
/// `{key: value, ...}`, a Boolean or integer its literal, a string or text
/// its JSON string; any other kind is its canonical JSON. `None` when
/// `value` has no `type` member (FR-650's run value form), or when a
/// record, tuple, union or enum is malformed or its `name` is not a
/// declaration identity text, so the caller keeps the JSON spelling.
///
/// The spelling runs on an explicit stack, so a value of any depth spells on
/// a small native stack.
#[implements("FR-865-AC-2")]
pub(crate) fn value_text(value: &Value) -> Option<String> {
    // Only a typed canonical value is spelled; FR-650's run value form (no
    // `type` member) keeps its JSON.
    member(value, "type")?.as_str()?;
    let mut out = String::new();
    let mut pieces = alloc::vec![Piece::Value(value)];
    while let Some(piece) = pieces.pop() {
        let value = match piece {
            Piece::Text(text) => {
                out.push_str(&text);
                continue;
            }
            Piece::Value(value) => value,
        };
        let kind = member(value, "type").and_then(Value::as_str);
        match kind {
            Some("boolean") => match member(value, "value")? {
                Value::Bool(flag) => out.push_str(if *flag { "true" } else { "false" }),
                _ => return None,
            },
            Some("integer") => out.push_str(member(value, "value")?.as_str()?),
            Some("string" | "text") => {
                let text = member(value, "value")?;
                text.as_str()?;
                out.push_str(&text.to_string());
            }
            Some("enum") => {
                let name = declared_name(member(value, "name")?)?;
                let case = member(value, "member")?.as_str()?;
                out.push_str(&format!("{name}::{case}"));
            }
            Some("record") => {
                let name = declared_name(member(value, "name")?)?;
                let fields = array(value, "fields")?;
                if fields.is_empty() {
                    out.push_str(&format!("{name} {{}}"));
                    continue;
                }
                let mut items = Vec::with_capacity(fields.len());
                for field in fields {
                    let label = member(field, "name")?.as_str()?;
                    let slot = member(field, "value")?;
                    let mut item = alloc::vec![Piece::Text(format!("{label}: "))];
                    item.push(if slot.is_null() {
                        Piece::Text(String::from("none"))
                    } else {
                        Piece::Value(slot)
                    });
                    items.push(item);
                }
                push_list(&mut pieces, format!("{name} {{ "), items, " }");
            }
            Some("tuple") => {
                let name = declared_name(member(value, "name")?)?;
                let items = singles(array(value, "components")?);
                push_list(&mut pieces, format!("{name}("), items, ")");
            }
            Some("union") => {
                let name = declared_name(member(value, "name")?)?;
                let case = member(value, "member")?.as_str()?;
                let components = array(value, "components")?;
                if components.is_empty() {
                    out.push_str(&format!("{name}::{case}"));
                } else {
                    push_list(
                        &mut pieces,
                        format!("{name}::{case}("),
                        singles(components),
                        ")",
                    );
                }
            }
            Some("option") => match member(value, "value")? {
                Value::Null => out.push_str("none"),
                inner => {
                    pieces.push(Piece::Text(String::from(")")));
                    pieces.push(Piece::Value(inner));
                    pieces.push(Piece::Text(String::from("some(")));
                }
            },
            Some(collection @ ("sequence" | "ordered-set" | "set" | "bag")) => {
                let (open, close) = if matches!(collection, "set" | "bag") {
                    ("{", "}")
                } else {
                    ("[", "]")
                };
                let items = singles(array(value, "elements")?);
                push_list(&mut pieces, open.to_owned(), items, close);
            }
            Some("map") => {
                let mut items = Vec::new();
                for entry in array(value, "entries")? {
                    items.push(alloc::vec![
                        Piece::Value(member(entry, "key")?),
                        Piece::Text(String::from(": ")),
                        Piece::Value(member(entry, "value")?),
                    ]);
                }
                push_list(&mut pieces, String::from("{"), items, "}");
            }
            _ => out.push_str(&String::from_utf8(encode_value(value).ok()?).ok()?),
        }
    }
    Some(out)
}

fn singles(values: &[Value]) -> Vec<Vec<Piece<'_>>> {
    values
        .iter()
        .map(|value| alloc::vec![Piece::Value(value)])
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::json;

    fn name(node: &str) -> Value {
        json!(format!(r#"{{"node":"{node}","package":"example:rec"}}"#))
    }

    /// FR-865-AC-2: nested records, sequences of records, enums, unions,
    /// options and maps spell their declared names.
    #[test]
    #[trace("FR-865-AC-2")]
    fn nested_values_spell_declared_names() {
        let point = |x: &str| {
            json!({"type": "record", "name": name("Point"),
                "fields": [{"name": "x", "value": {"type": "integer", "value": x}}]})
        };
        let value = json!({"type": "record", "name": name("Shape"), "fields": [
            {"name": "corners", "value": {"type": "sequence", "elements": [point("0"), point("2")]}},
            {"name": "color", "value": {"type": "enum", "name": name("Color"), "member": "Green"}},
            {"name": "note", "value": null},
            {"name": "pick", "value": {"type": "option", "value": {"type": "union",
                "name": name("Pick"), "member": "one", "components": [{"type": "boolean", "value": true}]}}},
            {"name": "tags", "value": {"type": "map", "entries": [
                {"key": {"type": "string", "value": "a"}, "value": {"type": "tuple",
                    "name": name("Pair"), "components": [point("1"), {"type": "set", "elements": []}]}}]}},
        ]});
        assert_eq!(
            value_text(&value).as_deref(),
            Some(
                "Shape { corners: [Point { x: 0 }, Point { x: 2 }], color: Color::Green, \
                 note: none, pick: some(Pick::one(true)), tags: {\"a\": Pair(Point { x: 1 }, {})} }"
            )
        );
    }

    /// A `name` that is not exactly a declaration identity text keeps the
    /// caller's JSON spelling.
    #[test]
    #[trace("FR-865-AC-2")]
    fn a_name_that_is_not_an_identity_text_has_no_value_text() {
        for name in [
            json!("Point"),
            json!(r#"{"node":"Point"}"#),
            json!(r#"{"package":"example:rec","node":"Point"}"#),
            json!(r#"{"node":"Point","package":"example:rec","x":1}"#),
        ] {
            let value = json!({"type": "record", "name": name, "fields": []});
            assert_eq!(value_text(&value), None, "{value}");
        }
        assert_eq!(value_text(&json!({"integer": "7"})), None);
    }
}
