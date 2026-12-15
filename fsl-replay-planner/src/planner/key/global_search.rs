// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-331 GlobalSearchTemporal. The subject is opaque canonical text in
//! the slot key, so validate its complete shape before constructing the key.
use super::{array, check_members, child, count, object, read_node, string, Fault};
use fsl_foundation::scalar_wire::U64String;
use ix_trace_rs::implements;
use serde::Deserialize;
use serde_json::{Map, Value};

#[implements("FSpec-FR-331-AC-75", "FR-529-AC-13")]
pub(super) fn validate(temporal: &Map<String, Value>, path: &str) -> Result<(), Fault> {
    check_members(
        temporal,
        path,
        &["item_kind", "subject", "fairness"],
        &["limits"],
    )?;
    let path = child(path, "subject");
    let subject = object(&temporal["subject"], &path)?;
    check_members(
        subject,
        &path,
        &["initial_states", "universes", "proof_bounds", "protocol"],
        &[],
    )?;
    for name in ["initial_states", "universes"] {
        identities(&subject[name], &child(&path, name))?;
    }
    let bounds = child(&path, "proof_bounds");
    for (index, bound) in array(&subject["proof_bounds"], &bounds)?.iter().enumerate() {
        proof_bound(bound, &format!("{bounds}/{index}"))?;
    }
    protocol(&subject["protocol"], &child(&path, "protocol"))
}

fn nonempty(value: &Value, path: &str) -> Result<(), Fault> {
    if string(value, path)?.is_empty() {
        return Err(Fault::invalid(path.to_owned()));
    }
    Ok(())
}

#[implements("FSpec-FR-331-AC-75", "FR-529-AC-13")]
fn identity(value: &Value, path: &str) -> Result<(), Fault> {
    let members = object(value, path)?;
    check_members(members, path, &["authority", "identity"], &[])?;
    nonempty(&members["authority"], &child(path, "authority"))?;
    nonempty(&members["identity"], &child(path, "identity"))
}

#[implements("FSpec-FR-331-AC-75", "FR-529-AC-13")]
fn identities(value: &Value, path: &str) -> Result<(), Fault> {
    for (index, id) in array(value, path)?.iter().enumerate() {
        identity(id, &format!("{path}/{index}"))?;
    }
    Ok(())
}

#[implements("FSpec-FR-331-AC-75", "FR-529-AC-13")]
fn protocol(value: &Value, path: &str) -> Result<(), Fault> {
    let fields = object(value, path)?;
    check_members(
        fields,
        path,
        &["protocol"],
        &["over", "roles", "capacities"],
    )?;
    nonempty(&fields["protocol"], &child(path, "protocol"))?;
    if let Some(over) = fields.get("over").filter(|value| !value.is_null()) {
        let path = child(path, "over");
        let binding = object(over, &path)?;
        check_members(binding, &path, &["reference"], &[])?;
        let path = child(&path, "reference");
        let reference = object(&binding["reference"], &path)?;
        check_members(reference, &path, &["population", "key"], &[])?;
        for name in ["population", "key"] {
            nonempty(&reference[name], &child(&path, name))?;
        }
    }
    if let Some(roles) = fields.get("roles") {
        let path = child(path, "roles");
        for (name, role) in object(roles, &path)? {
            role_selection(role, &child(&path, name))?;
        }
    }
    if let Some(capacities) = fields.get("capacities") {
        let path = child(path, "capacities");
        for (name, capacity) in object(capacities, &path)? {
            let field = child(&path, name);
            string(capacity, &field)?;
            if U64String::deserialize(capacity).is_err() {
                return Err(Fault::invalid(field));
            }
        }
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-331-AC-75", "FR-529-AC-13")]
fn role_selection(value: &Value, path: &str) -> Result<(), Fault> {
    let fields = object(value, path)?;
    check_members(
        fields,
        path,
        &["type", "selection"],
        &["expected_role_spec", "selected_scope", "quire_assignment"],
    )?;
    let tag = child(path, "type");
    if string(&fields["type"], &tag)? != "model-binding" {
        return Err(Fault::invalid(tag));
    }
    nonempty(&fields["selection"], &child(path, "selection"))?;
    for name in ["expected_role_spec", "selected_scope"] {
        if let Some(id) = fields.get(name).filter(|value| !value.is_null()) {
            identity(id, &child(path, name))?;
        }
    }
    if let Some(assignment) = fields
        .get("quire_assignment")
        .filter(|value| !value.is_null())
    {
        let path = child(path, "quire_assignment");
        let members = object(assignment, &path)?;
        let required = [
            "declaration",
            "principal",
            "role_spec",
            "assigned_principal",
            "assigned_role",
            "assignment",
            "applies_to_scope",
            "classification",
        ];
        check_members(members, &path, &required, &[])?;
        for name in &required[..6] {
            identity(&members[*name], &child(&path, name))?;
        }
        identities(
            &members["applies_to_scope"],
            &child(&path, "applies_to_scope"),
        )?;
        let tag = child(&path, "classification");
        if !matches!(
            string(&members["classification"], &tag)?,
            "not_yet_effective" | "effective" | "expired" | "out_of_scope"
        ) {
            return Err(Fault::invalid(tag));
        }
    }
    Ok(())
}

fn index(value: &Value, path: &str) -> Result<(), Fault> {
    if count(value, path)? > u64::from(u32::MAX) {
        return Err(Fault::invalid(path.to_owned()));
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-331-AC-75", "FR-529-AC-13")]
fn domain(value: &Value, path: &str) -> Result<(), Fault> {
    let fields = object(value, path)?;
    let tag = child(path, "type");
    match string(super::require(fields, "type", path)?, &tag)? {
        "node" => {
            check_members(fields, path, &["type", "node", "path"], &[])?;
            read_node(&fields["node"], &child(path, "node"))?;
            let path = child(path, "path");
            for (i, part) in array(&fields["path"], &path)?.iter().enumerate() {
                index(part, &format!("{path}/{i}"))?;
            }
            Ok(())
        }
        "population" => {
            check_members(fields, path, &["type", "member_type", "ordinal"], &[])?;
            read_node(&fields["member_type"], &child(path, "member_type"))?;
            index(&fields["ordinal"], &child(path, "ordinal"))
        }
        _ => Err(Fault::invalid(tag)),
    }
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-331-AC-75", "FR-529-AC-13")]
fn proof_bound(value: &Value, path: &str) -> Result<(), Fault> {
    let fields = object(value, path)?;
    check_members(fields, path, &["domain", "kind", "bound"], &[])?;
    domain(&fields["domain"], &child(path, "domain"))?;
    let kind = child(path, "kind");
    let expected = match string(&fields["kind"], &kind)? {
        "collection" | "population" => "cardinality",
        "recursive" => "depth",
        "integer" => "integer-range",
        _ => return Err(Fault::invalid(kind)),
    };
    let path = child(path, "bound");
    let bound = object(&fields["bound"], &path)?;
    let tag = child(&path, "type");
    if string(super::require(bound, "type", &path)?, &tag)? != expected {
        return Err(Fault::invalid(tag));
    }
    if expected == "integer-range" {
        check_members(bound, &path, &["type", "lower", "upper"], &[])?;
        for name in ["lower", "upper"] {
            let path = child(&path, name);
            let text = string(&bound[name], &path)?;
            let digits = text.strip_prefix('-').unwrap_or(text);
            if text != "0"
                && (digits.is_empty()
                    || digits.starts_with('0')
                    || !digits.bytes().all(|b| b.is_ascii_digit()))
            {
                return Err(Fault::invalid(path));
            }
        }
    } else {
        check_members(bound, &path, &["type", "maximum"], &[])?;
        let maximum = child(&path, "maximum");
        if count(&bound["maximum"], &maximum)? == 0 && expected == "depth" {
            return Err(Fault::invalid(maximum));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;
