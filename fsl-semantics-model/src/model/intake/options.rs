// SPDX-License-Identifier: AGPL-3.0-or-later
//! Option admission on neutral documents, independently of byte validation.

use super::{
    meaning, missing_reference, read_value_type_ref, type_identity_segment, DomainPackageRecord,
    MemberPath, MemberRoot, ModelRefusal, ModelRefusalCause, NodeCtx, OptionTypeRecord, Refusals,
    TypeNodeReader, ValueTypeRef,
};
use filament_checked::key::DeclarationKey;
use ix_trace_rs::implements;
use serde_json::Value;
use std::collections::HashMap;

#[cfg(all(test, feature = "test-heavy"))]
mod tests;

/// Follow package aliases without assuming that the outer reader ran.
#[implements("FSpec-FR-154-AC-40", "FSpec-FR-154-AC-41")]
#[ix_trace_rs::string_edge]
fn terminal<'a>(types: &'a [Value], reference: &'a str) -> (&'a str, Option<&'a Value>) {
    let mut current = reference;
    for _ in 0..=types.len() {
        let Some(node) = types
            .iter()
            .find(|node| node.get("identity").and_then(Value::as_str) == Some(current))
        else {
            return (current, None);
        };
        if node.get("kind").and_then(Value::as_str) != Some("alias") {
            return (current, Some(node));
        }
        let Some(target) = node.get("target").and_then(Value::as_str) else {
            return (current, Some(node));
        };
        current = target;
    }
    (current, None)
}

#[implements("FSpec-FR-154-AC-40", "FSpec-FR-154-AC-41")]
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-154-AC-53")]
fn validate_inner(
    package: &str,
    types: &[Value],
    node: &Value,
    at: &str,
    meanings: &HashMap<&str, &str>,
) -> Result<(), ModelRefusal> {
    let ctx = NodeCtx::new(node, at);
    let inner = ctx.str_field("inner")?;
    if type_identity_segment(package, inner).is_some()
        && !types
            .iter()
            .any(|node| node.get("identity").and_then(Value::as_str) == Some(inner))
    {
        return Err(missing_reference(
            node,
            format!("{at}.inner"),
            inner,
            MemberPath::type_definition().name("inner"),
        ));
    }
    let (identity, definition) = terminal(types, inner);
    let invalid = identity == "ix://filament/native/Clock"
        || definition.is_some_and(|definition| {
            definition.get("kind").and_then(Value::as_str) == Some("option")
                || (meanings.get(identity) == Some(&meaning::VALUE_TYPE)
                    && definition
                        .get("target")
                        .and_then(Value::as_str)
                        .is_some_and(|target| {
                            terminal(types, target).0 == "ix://filament/native/Clock"
                        }))
        })
        || meanings.get(identity).is_some_and(|value| {
            matches!(
                *value,
                meaning::EVENT_TYPE
                    | meaning::STATE_MACHINE
                    | meaning::PROCESS
                    | meaning::PERSISTENCE_INTERFACE
                    | meaning::NAMESPACE
            )
        });
    if invalid {
        return Err(ctx.malformed_in("inner", "an option wraps one non-option data value type"));
    }
    Ok(())
}

/// Each forbidden declaration member has one refusal, before constraints.
#[implements("FSpec-FR-154-AC-41")]
#[ix_trace_rs::string_edge]
fn shape_refusals(type_value: &Value, at: &str) -> Vec<ModelRefusal> {
    let ctx = NodeCtx::new(type_value, at);
    let mut refusals = Vec::new();
    for member in [
        "bound",
        "clauses",
        "fields",
        "identityFields",
        "items",
        "keys",
        "operations",
        "positions",
        "relationships",
        "supertypes",
        "target",
        "values",
        "variants",
    ] {
        if type_value.get(member).is_some() {
            refusals.push(ctx.malformed_in(member, format!("an option type declares no {member}")));
        }
    }
    match ctx.array_field("constraints") {
        Ok(constraints) if !constraints.is_empty() => {
            refusals.push(ctx.malformed_in("constraints", "an option type carries no constraints"))
        }
        Err(refusal) => refusals.push(refusal),
        Ok(_) => {}
    }
    refusals
}

#[implements("FSpec-FR-154-AC-40", "FSpec-FR-154-AC-41")]
fn checked_inner(
    reader: &TypeNodeReader<'_>,
    type_value: &Value,
    at: &str,
) -> Result<ValueTypeRef, Refusals> {
    let mut shape = shape_refusals(type_value, at).into_iter();
    let inner = read_inner(reader, type_value, at);
    if let Some(first) = shape.next() {
        let mut rest: Vec<_> = shape.collect();
        if let Err(refusal) = inner {
            rest.push(refusal);
        }
        return Err(Refusals::new(first, rest));
    }
    inner.map_err(Into::into)
}

#[implements("FSpec-FR-154-AC-39", "FSpec-FR-154-AC-40", "FSpec-FR-154-AC-41")]
#[ix_trace_rs::string_edge]
fn read_inner(
    reader: &TypeNodeReader<'_>,
    type_value: &Value,
    at: &str,
) -> Result<ValueTypeRef, ModelRefusal> {
    let ctx = NodeCtx::new(type_value, at);
    let identity = ctx.str_field("identity")?;
    let inner = reader
        .semantic
        .and_then(|document| document.option_inner(identity))
        .or_else(|| type_value.get("inner").and_then(Value::as_str));
    let Some(inner) = inner else {
        return Err(ctx.malformed_in("inner", "missing or not a string"));
    };
    let inner =
        read_value_type_ref(reader.package, &ctx, inner, false).map_err(|mut refusal| {
            if let ModelRefusalCause::IntakeMalformedDeclaration { member, .. } = &mut refusal.cause
            {
                *member = MemberPath::type_definition().name("inner");
            }
            refusal
        })?;
    validate_inner(
        reader.package,
        reader.raw_types,
        type_value,
        at,
        reader.type_meanings,
    )?;
    Ok(inner)
}

/// Read an option's own shape and data payload before exposing its record.
#[implements("FSpec-FR-154-AC-39", "FSpec-FR-154-AC-40", "FSpec-FR-154-AC-41")]
pub(super) fn read(
    reader: &TypeNodeReader<'_>,
    type_value: &Value,
    at: &str,
    key: DeclarationKey,
) -> Result<Vec<DomainPackageRecord>, Refusals> {
    let inner = checked_inner(reader, type_value, at)?;
    Ok(vec![DomainPackageRecord::OptionType(OptionTypeRecord {
        key,
        inner,
    })])
}

/// A refused option reports only at its declaration, never at its users.
#[implements("FSpec-FR-154-AC-40", "FSpec-FR-154-AC-41")]
#[ix_trace_rs::string_edge]
fn admitted_option(reader: &TypeNodeReader<'_>, reference: &str) -> Option<()> {
    let (_, node) = terminal(reader.raw_types, reference);
    let node = node.filter(|node| node.get("kind").and_then(Value::as_str) == Some("option"))?;
    let identity = node.get("identity").and_then(Value::as_str)?;
    let position = reader.type_positions.get(identity)?;
    if checked_inner(reader, node, &format!("$.types[{position}]")).is_ok() {
        Some(())
    } else {
        None
    }
}

#[implements("FSpec-FR-154-AC-41")]
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-154-AC-3")]
pub(super) fn validate_constraints(
    reader: &TypeNodeReader<'_>,
    node: &Value,
    at: &str,
    owner: &NodeCtx<'_>,
) -> Result<(), Refusals> {
    let mut refusals = Vec::new();
    for (index, constraint) in node
        .get("constraints")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .enumerate()
    {
        let Some(subject) = constraint.get("appliesTo").and_then(Value::as_str) else {
            continue;
        };
        if admitted_option(reader, subject).is_some() {
            let constraint_at = format!("{at}.constraints[{index}]");
            refusals.push(super::malformed_on(
                owner.str_field("identity")?,
                constraint,
                &constraint_at,
                MemberPath::from_document_location(&constraint_at).name("appliesTo"),
                "a constraint cannot apply to an option value type",
            ));
        }
    }
    collected(refusals)
}

/// Keep distinct member declarations in node order and each node's checks stable.
#[implements("FSpec-FR-154-AC-3")]
fn collected(mut refusals: Vec<ModelRefusal>) -> Result<(), Refusals> {
    refusals.sort_by(|left, right| super::refusal_node(left).cmp(&super::refusal_node(right)));
    match Refusals::try_from(refusals) {
        Ok(refusals) => Err(refusals),
        Err(_) => Ok(()),
    }
}

#[implements("FSpec-FR-154-AC-40")]
#[ix_trace_rs::string_edge]
pub(super) fn validate_reference_target(
    reader: &TypeNodeReader<'_>,
    node: &Value,
    at: &str,
    target: &str,
) -> Result<(), ModelRefusal> {
    if admitted_option(reader, target).is_some() {
        return Err(NodeCtx::new(node, at).malformed_in(
            "target",
            "a reference names an object, not an option value type",
        ));
    }
    Ok(())
}

#[implements("FSpec-FR-154-AC-40", "FR-056-AC-65")]
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-154-AC-41")]
fn validate_presence(
    reader: &TypeNodeReader<'_>,
    member: &Value,
    ctx: NodeCtx<'_>,
    path: MemberPath,
) -> Result<(), ModelRefusal> {
    if member.get("presence").and_then(Value::as_str) != Some("optional") {
        return Ok(());
    }
    let Some(reference) = member.get("typeRef").and_then(Value::as_str) else {
        return Ok(());
    };
    let multiplicity = member.get("multiplicity");
    let single = multiplicity
        .and_then(|value| value.get("lower"))
        .and_then(Value::as_u64)
        == Some(1)
        && multiplicity
            .and_then(|value| value.get("upper"))
            .and_then(Value::as_u64)
            == Some(1);
    if single && admitted_option(reader, reference).is_some() {
        return Err(ctx.malformed_member(path, "optional presence cannot wrap an Option<T> twice"));
    }
    Ok(())
}

#[implements("FSpec-FR-154-AC-40", "FR-056-AC-65")]
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-154-AC-41")]
#[implements("FSpec-FR-154-AC-3")]
pub(super) fn validate_members(
    reader: &TypeNodeReader<'_>,
    node: &Value,
    at: &str,
) -> Result<(), Refusals> {
    let mut refusals = Vec::new();
    let mut keep = |result: Result<(), Refusals>| {
        if let Err(errors) = result {
            refusals.extend(errors.iter().cloned());
        }
    };
    for (index, field) in node
        .get("fields")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .enumerate()
    {
        let field_at = format!("{at}.fields[{index}]");
        keep(validate_constraints(
            reader,
            field,
            &field_at,
            &NodeCtx::new(field, &field_at),
        ));
        keep(
            validate_presence(
                reader,
                field,
                NodeCtx::new(field, format!("{at}.fields[{index}]")),
                MemberPath::new(MemberRoot::Field).name("presence"),
            )
            .map_err(Refusals::from),
        );
    }
    for (operation_index, operation) in node
        .get("operations")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .enumerate()
    {
        for (index, param) in operation
            .get("params")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .enumerate()
        {
            let operation_at = format!("{at}.operations[{operation_index}]");
            let parameter_at = format!("{operation_at}.params[{index}]");
            keep(validate_constraints(
                reader,
                param,
                &parameter_at,
                &NodeCtx::new(operation, &operation_at),
            ));
            keep(
                validate_presence(
                    reader,
                    param,
                    NodeCtx::new(operation, operation_at.clone()),
                    MemberPath::new(MemberRoot::Operation)
                        .name("params")
                        .index(index)
                        .name("presence"),
                )
                .map_err(Refusals::from),
            );
        }
        if let Some(result) = operation.get("returns") {
            let operation_at = format!("{at}.operations[{operation_index}]");
            keep(validate_constraints(
                reader,
                result,
                &format!("{operation_at}.returns"),
                &NodeCtx::new(operation, &operation_at),
            ));
        }
    }
    collected(refusals)
}
