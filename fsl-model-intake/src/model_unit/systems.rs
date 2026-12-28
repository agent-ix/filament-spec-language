// SPDX-License-Identifier: AGPL-3.0-or-later
//! Readers for system interface, topology, and allocation declarations.

use super::*;

#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-24")]
pub(super) fn read_systems_interface(
    tokens: &[Token],
    index: usize,
    package: &str,
    parsed: &FormsSource,
    refusal: &mut Option<Span>,
) -> Option<(ObjectRead, usize)> {
    let (mut interface, next) = read_object(tokens, index, package, parsed, refusal)?;
    interface.wire["kind"]["name"] = json!("interface");
    if let Some(fields) = interface.wire["fields"].as_array_mut() {
        for field in fields {
            let is_collection = field["identity"]
                .as_str()
                .and_then(|identity| identity.rsplit('/').next())
                .is_some_and(|name| interface.collection_fields.contains(name));
            if !is_collection {
                field["multiplicity"]["unique"] = json!(false);
            }
        }
    }
    interface.wire.as_object_mut()?.remove("identityFields");
    interface.wire.as_object_mut()?.remove("relationships");
    let features = interface.wire["fields"]
        .as_array()?
        .iter()
        .chain(interface.wire["operations"].as_array()?)
        .filter_map(|feature| {
            let identity = feature.get("identity")?.as_str()?;
            Some((identity.rsplit('/').next()?.to_owned(), identity.to_owned()))
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    let feature_order = tokens[index..next]
        .iter()
        .enumerate()
        .filter(|(offset, token)| {
            token.text == "operation"
                || tokens[index + offset + 1..next]
                    .first()
                    .is_some_and(|after| after.text == ":")
        })
        .filter_map(|(offset, token)| {
            let feature_name = if token.text == "operation" {
                tokens.get(index + offset + 1)?.text.as_str()
            } else {
                token.text.as_str()
            };
            features.get(feature_name).cloned()
        })
        .collect::<Vec<_>>();
    interface.wire["featureOrder"] = json!(feature_order);
    Some((interface, next))
}

#[ix_trace_rs::string_edge]
pub(super) fn read_systems_part(
    tokens: &[Token],
    mut index: usize,
    package: &str,
    parsed: &FormsSource,
) -> Option<(Value, String, usize)> {
    let start = tokens.get(index)?.span.start;
    index += 1;
    let name = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != ":" {
        return None;
    }
    index += 1;
    let declared_type = tokens.get(index)?.text.clone();
    index += 1;
    let (lower, upper, ordered, unique, next) = read_multiplicity(tokens, index)?;
    index = next;
    if tokens.get(index)?.text != "in" {
        return None;
    }
    index += 1;
    let owner = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != ";" {
        return None;
    }
    let end = tokens.get(index)?.span.end;
    index += 1;
    Some((
        json!({
            "identity": format!("ix://{package}/{name}"),
            "displayName": name,
            "kind": {"module": package, "name": "part"},
            "roles": [], "origin": source_origin(parsed, Span { start, end }),
            "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "owner": format!("ix://{package}/{owner}"),
            "declaredType": format!("ix://{package}/{declared_type}"),
            "multiplicity": {"lower": lower, "upper": upper, "ordered": ordered, "unique": unique},
        }),
        name,
        index,
    ))
}

#[ix_trace_rs::string_edge]
pub(super) fn read_systems_port(
    tokens: &[Token],
    mut index: usize,
    package: &str,
    parsed: &FormsSource,
) -> Option<(Value, String, usize)> {
    let start = tokens.get(index)?.span.start;
    index += 1;
    let name = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != ":" {
        return None;
    }
    index += 1;
    let interface_type = tokens.get(index)?.text.clone();
    index += 1;
    let (lower, upper, ordered, unique, next) = read_multiplicity(tokens, index)?;
    index = next;
    let direction = tokens.get(index)?.text.clone();
    if !matches!(direction.as_str(), "in" | "out" | "inout") {
        return None;
    }
    index += 1;
    if tokens.get(index)?.text != "on" {
        return None;
    }
    index += 1;
    let owner = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != ";" {
        return None;
    }
    let end = tokens.get(index)?.span.end;
    index += 1;
    Some((
        json!({
            "identity": format!("ix://{package}/{name}"),
            "displayName": name,
            "kind": {"module": package, "name": "port"},
            "roles": [], "origin": source_origin(parsed, Span { start, end }),
            "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "owner": format!("ix://{package}/{owner}"),
            "interfaceType": format!("ix://{package}/{interface_type}"),
            "direction": direction,
            "multiplicity": {"lower": lower, "upper": upper, "ordered": ordered, "unique": unique},
        }),
        name,
        index,
    ))
}

#[ix_trace_rs::string_edge]
pub(super) fn read_systems_connection(
    tokens: &[Token],
    mut index: usize,
    package: &str,
    parsed: &FormsSource,
) -> Option<ConnectionDeclaration> {
    let start = tokens.get(index)?.span.start;
    index += 1;
    let name = tokens.get(index)?.text.clone();
    index += 1;
    let source_part = tokens.get(index)?.clone();
    index += 1;
    if tokens.get(index)?.text != "." {
        return None;
    }
    index += 1;
    let source_port = tokens.get(index)?.clone();
    index += 1;
    let operator = tokens.get(index)?.text.clone();
    if operator != "->" && operator != "<->" {
        return None;
    }
    index += 1;
    let target_part = tokens.get(index)?.clone();
    index += 1;
    if tokens.get(index)?.text != "." {
        return None;
    }
    index += 1;
    let target_port = tokens.get(index)?.clone();
    index += 1;
    if tokens.get(index)?.text != ";" {
        return None;
    }
    let end = tokens.get(index)?.span.end;
    index += 1;
    let identity = format!("ix://{package}/{name}");
    let source_end = json!({
        "type": format!("ix://{package}/{}", source_port.text),
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
    });
    let target_end = json!({
        "type": format!("ix://{package}/{}", target_port.text),
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
    });
    Some(ConnectionDeclaration {
        wire: json!({
            "identity": identity,
            "displayName": name,
            "kind": {"module": package, "name": "connection"},
            "roles": [], "origin": source_origin(parsed, Span { start, end }),
            "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "sourceEnd": source_end, "targetEnd": target_end,
            "flowDirection": if operator == "->" { "source-to-target" } else { "bidirectional" },
        }),
        name,
        next: index,
        ends: [
            ConnectionEnd {
                part: source_part,
                port: source_port,
            },
            ConnectionEnd {
                part: target_part,
                port: target_port,
            },
        ],
    })
}

#[ix_trace_rs::string_edge]
pub(super) fn validate_connection_end(
    parsed: &FormsSource,
    package: &str,
    types: &[Value],
    other_declarations: &[(&[Value], &str)],
    end: &ConnectionEnd,
) -> Result<(), Vec<CompleteDiagnostic>> {
    let mut port_owner = None;
    for (token, required_kind) in [(&end.part, "part"), (&end.port, "port")] {
        let key = format!("ix://{package}/{}", token.text);
        let declaration = types
            .iter()
            .map(|node| (node, "unknown"))
            .chain(
                other_declarations
                    .iter()
                    .flat_map(|(nodes, kind)| nodes.iter().map(move |node| (node, *kind))),
            )
            .find(|(node, _)| {
                node["identity"] == key
                    || node["displayName"] == token.text
                    || node["name"] == token.text
            });
        let Some((node, fallback_kind)) = declaration else {
            return Err(vec![diagnostic(
                parsed,
                CompleteCode::MissingDeclaration,
                CompleteCause::MissingDeclaration,
                token.span,
                format!("connection end requires {required_kind} {key}, which is not declared"),
            )]);
        };
        let actual_kind = node["kind"]["name"].as_str().unwrap_or(fallback_kind);
        if actual_kind != required_kind {
            return Err(vec![diagnostic(
                parsed,
                CompleteCode::InvalidModelBinding,
                CompleteCause::WrongExport,
                token.span,
                format!("connection end {key} requires {required_kind}, found {actual_kind}"),
            )]);
        }
        if required_kind == "port" {
            port_owner = node["owner"].as_str();
        }
    }
    let written_owner = format!("ix://{package}/{}", end.part.text);
    if port_owner != Some(written_owner.as_str()) {
        return Err(vec![diagnostic(
            parsed,
            CompleteCode::InvalidModelBinding,
            CompleteCause::MalformedDeclaration,
            end.part.span,
            format!(
                "Port ix://{package}/{} has declared owner {}, but connection end names {written_owner}",
                end.port.text,
                port_owner.unwrap_or("<missing>"),
            ),
        )]);
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
pub(super) fn read_systems_allocation(
    tokens: &[Token],
    mut index: usize,
    package: &str,
    parsed: &FormsSource,
) -> Option<(Value, String, usize)> {
    let start = tokens.get(index)?.span.start;
    index += 1;
    let name = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != "from" {
        return None;
    }
    index += 1;
    let source = tokens.get(index)?.text.clone();
    index += 1;
    let mut source_member = None;
    if tokens.get(index).is_some_and(|token| token.text == "::") {
        index += 1;
        source_member = Some(tokens.get(index)?.text.clone());
        index += 1;
    }
    if tokens.get(index)?.text != "to" {
        return None;
    }
    index += 1;
    let target = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != ";" {
        return None;
    }
    let end = tokens.get(index)?.span.end;
    index += 1;
    let source = source_member.map_or_else(
        || format!("ix://{package}/{source}"),
        |member| format!("ix://{package}/{source}/{member}"),
    );
    Some((
        json!({
            "identity": format!("ix://{package}/{name}"),
            "displayName": name,
            "kind": {"module": package, "name": "allocation"},
            "roles": [], "origin": source_origin(parsed, Span { start, end }),
            "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "sourceElement": source,
            "targetElement": format!("ix://{package}/{target}"),
        }),
        name,
        index,
    ))
}
