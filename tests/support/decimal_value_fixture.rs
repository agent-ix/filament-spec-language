// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored Decimal fixtures shared by producer and neutral-reader controls.

use serde_json::{json, Value};

pub(super) const GOLDEN: &[u8] = include_bytes!("../fixtures/decimal-value-types.semantic-ir.json");

pub(super) fn golden() -> Value {
    serde_json::from_slice(GOLDEN).expect("golden JSON")
}

/// The type definition `name` of the golden package.
pub(super) fn type_mut<'a>(document: &'a mut Value, name: &str) -> &'a mut Value {
    let identity = format!("ix://test/decimal/{name}");
    document["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == identity.as_str())
        .expect("the type is declared")
}

/// The field `name` of `Meter`.
pub(super) fn field_mut<'a>(document: &'a mut Value, name: &str) -> &'a mut Value {
    type_mut(document, "Meter")["fields"]
        .as_array_mut()
        .expect("fields")
        .iter_mut()
        .find(|field| field["name"] == name)
        .expect("the field is declared")
}

/// Renames the alias `Rate` to `Amount`, and the `rate` field's reference to it,
/// so the document names no declaration it does not carry.
pub(super) fn rename_rate_to_amount(document: &mut Value) -> &mut Value {
    let identity = "ix://test/decimal/Amount";
    field_mut(document, "rate")["typeRef"] = identity.into();
    let amount = type_mut(document, "Rate");
    amount["identity"] = identity.into();
    amount["displayName"] = "Amount".into();
    amount["origin"]["generated"]["generatorIdentity"] = identity.into();
    amount["origin"]["generated"]["inputIdentities"] = json!([identity]);
    amount
}

/// A bound constraint on the type `owner`, with an identity of its own.
pub(super) fn bound(owner: &str, tag: &str, keyword: &str, value: Value) -> Value {
    let owner = format!("ix://test/decimal/{owner}");
    let identity = format!("{owner}/constraints/{tag}");
    json!({
        "identity": identity, "keyword": keyword, "operands": {"value": value},
        "appliesTo": owner, "diagnosticCode": format!("bound.{keyword}"),
        "origin": {"generated": {
            "generatorIdentity": identity, "generatorVersion": "1.0.0",
            "inputIdentities": [identity],
        }},
    })
}

pub(super) fn with_value_alias_construct(document: &mut Value) {
    document["constructs"]
        .as_array_mut()
        .expect("constructs")
        .push(json!({
            "kind": {"module": "test/decimal", "name": "value_alias"},
            "moduleVersion": "1.0.0",
            "construct": {
                "identity": "none", "shape": "alias", "members": {"target": "required"},
                "meaning": "filament.meaning.model.value-type/v1",
            },
        }));
}

/// A `Cash` value type bound to native Decimal by `target`, declared under the
/// alias-shaped construct, with no policy. It keeps every other member of the
/// golden `Price` value type it is derived from.
pub(super) fn cash_value_type(document: &mut Value) -> Value {
    let identity = "ix://test/decimal/Cash";
    let mut cash = type_mut(document, "Price").clone();
    let object = cash.as_object_mut().expect("Cash");
    object.remove("scalar");
    object.remove("decimal");
    object.insert("identity".to_owned(), identity.into());
    object.insert("displayName".to_owned(), "Cash".into());
    object.insert(
        "kind".to_owned(),
        json!({"module": "test/decimal", "name": "value_alias"}),
    );
    object.insert("target".to_owned(), "ix://filament/native/Decimal".into());
    cash["origin"]["generated"]["generatorIdentity"] = identity.into();
    cash["origin"]["generated"]["inputIdentities"] = json!([identity]);
    cash
}

/// An alias and member with their authored Decimal policy removed.
#[expect(dead_code, reason = "used by formatter identity integration coverage")]
pub(crate) fn policy_less_cash_alias_document() -> Value {
    let mut document = golden();
    let cash_identity = "ix://test/decimal/Cash";
    let mut cash = type_mut(&mut document, "Rate").clone();
    cash["identity"] = cash_identity.into();
    cash["displayName"] = "Cash".into();
    cash["constraints"] = json!([]);
    cash.as_object_mut().expect("Cash").remove("decimal");
    cash["origin"]["generated"]["generatorIdentity"] = cash_identity.into();
    cash["origin"]["generated"]["inputIdentities"] = json!([cash_identity]);
    document["types"].as_array_mut().expect("types").push(cash);

    let mut cash_field = field_mut(&mut document, "price").clone();
    cash_field["identity"] = "ix://test/decimal/Meter/cash".into();
    cash_field["name"] = "cash".into();
    cash_field["typeRef"] = cash_identity.into();
    type_mut(&mut document, "Meter")["fields"]
        .as_array_mut()
        .expect("Meter fields")
        .push(cash_field);

    document
}
/// The existing independently authored producer and semantic defect rows.
pub(super) fn policy_defects() -> Vec<(&'static str, Value, &'static str, &'static str, bool)> {
    let mut cases: Vec<(&str, Value, &str, &str, bool)> = Vec::new();
    let mut document = golden();
    type_mut(&mut document, "Soc")
        .as_object_mut()
        .expect("Soc")
        .remove("decimal");
    cases.push((
        "Soc without a policy",
        document,
        "malformed-declaration",
        "DECIMAL_POLICY_MISSING",
        true,
    ));
    let mut document = golden();
    field_mut(&mut document, "fee")
        .as_object_mut()
        .expect("fee")
        .remove("decimal");
    cases.push((
        "fee without a policy",
        document,
        "malformed-declaration",
        "DECIMAL_POLICY_MISSING",
        true,
    ));
    let mut document = golden();
    let amount = rename_rate_to_amount(&mut document);
    amount["constraints"] = json!([]);
    amount.as_object_mut().expect("Amount").remove("decimal");
    cases.push((
        "Amount without a policy",
        document,
        "malformed-declaration",
        "DECIMAL_POLICY_MISSING",
        true,
    ));
    let mut document = golden();
    field_mut(&mut document, "soc")["decimal"] = json!({"precision": 5, "scale": 2});
    cases.push((
        "two policies",
        document,
        "malformed-declaration",
        "DECIMAL_POLICY_CONFLICT",
        true,
    ));
    let mut document = golden();
    with_value_alias_construct(&mut document);
    let mut cash = cash_value_type(&mut document);
    cash["decimal"] = json!({"precision": 5, "scale": 2});
    document["types"].as_array_mut().expect("types").push(cash);
    cases.push((
        "policy on a target-bound value type",
        document,
        "malformed-declaration",
        "DECIMAL_POLICY_CONFLICT",
        false,
    ));
    let mut document = golden();
    type_mut(&mut document, "Soc")["decimal"] =
        json!({"precision": 5, "scale": 2, "rounding": "half_up"});
    cases.push((
        "policy with an extra member",
        document,
        "malformed-declaration",
        "rounding",
        true,
    ));
    let mut document = golden();
    type_mut(&mut document, "Half")["constraints"]
        .as_array_mut()
        .expect("constraints")
        .push(bound("Soc", "other-node", "min", json!("0.1")));
    cases.push((
        "bound held by another node",
        document,
        "malformed-declaration",
        "cannot be carried by another node",
        false,
    ));
    for (precision, scale) in [(39, 2), (0, 0), (2, 3)] {
        let mut document = golden();
        type_mut(&mut document, "Soc")["decimal"] = json!({"precision": precision, "scale": scale});
        cases.push((
            "policy schema",
            document,
            "malformed-declaration",
            "SCHEMA_VIOLATION",
            true,
        ));
    }
    for operand in [json!("0.001"), json!("1000"), json!("00"), json!(0)] {
        let mut document = golden();
        type_mut(&mut document, "Soc")["constraints"][0]["operands"]["value"] = operand;
        cases.push((
            "operand",
            document,
            "malformed-declaration",
            "INVALID_OPERAND",
            true,
        ));
    }
    let mut document = golden();
    type_mut(&mut document, "Soc")["unit"] = "ix://filament/unit/m".into();
    cases.push(("unit", document, "malformed-declaration", "unit", false));
    let mut document = golden();
    let enumerated = bound("Soc", "enumValues", "enumValues", json!(["0"]));
    let mut enumerated = enumerated;
    enumerated["operands"] = json!({"values": ["0"]});
    type_mut(&mut document, "Soc")["constraints"]
        .as_array_mut()
        .expect("constraints")
        .push(enumerated);
    cases.push((
        "enumValues",
        document.clone(),
        "declaration-form",
        "enumValues",
        false,
    ));
    type_mut(&mut document, "Soc")["unit"] = "ix://filament/unit/m".into();
    cases.push((
        "unit before enumValues",
        document,
        "malformed-declaration",
        "unit",
        false,
    ));
    let mut document = golden();
    type_mut(&mut document, "Soc")["constraints"]
        .as_array_mut()
        .expect("constraints")
        .push(bound("Soc", "min-again", "min", json!("0.5")));
    cases.push(("min twice", document, "malformed-declaration", "min", false));
    let mut document = golden();
    type_mut(&mut document, "Soc")["constraints"][0]["operands"]["value"] = "1.5".into();
    cases.push(("150 > 100", document, "malformed-declaration", "150", false));
    let mut document = golden();
    type_mut(&mut document, "Margin")["constraints"][1]["operands"]["value"] = "0.9".into();
    cases.push(("10 > 9", document, "malformed-declaration", "10", false));
    cases
}
