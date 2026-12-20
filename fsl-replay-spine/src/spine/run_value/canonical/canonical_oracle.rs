// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prior canonical converter, restricted to bounded oracle fixtures.
use super::*;
impl Forms<'_> {
    pub(super) fn oracle_canonical_input(
        &self,
        form: &Json,
        declared: &ValueType,
        path: &mut Path,
        position: &mut Position,
    ) -> Result<Json, ReadStop> {
        let node = position.next;
        position.preflight(form, node)?;
        position.next = position
            .next
            .checked_add(1)
            .ok_or(ReadStop::Fault("canonical-preorder-fits-u64"))?;
        if matches!(declared, ValueType::Population(_)) {
            // A tagged canonical value or a non-object is another kind than the
            // Population selection (FR-650: a form of another kind, or a `type`
            // naming another declaration, is wrong-value-kind).
            if !form.is_object() || form.get("type").is_some() {
                return Err(wrong_kind(path));
            }
            identity_form::closed(form, &["population"], path)?;
            return Ok(json!({"population": position.copied_selector(&form["population"], node)?}));
        }
        let object = form.as_object().ok_or_else(|| wrong_kind(path))?;
        let tag = object
            .get("type")
            .and_then(Json::as_str)
            .ok_or_else(|| wrong_kind(path))?;
        let wanted = match declared {
            ValueType::Boolean => "boolean",
            ValueType::Integer | ValueType::Int(_) => "integer",
            ValueType::Rational(_)
            | ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_) => "rational",
            ValueType::Decimal(_) => "decimal",
            ValueType::Float(float) => match float.width() {
                IeeeWidth::Binary32 => "float32",
                IeeeWidth::Binary64 => "float64",
            },
            ValueType::Text(_) => "text",
            ValueType::String => "string",
            ValueType::Bytes => "bytes",
            ValueType::JsonObject => "json_object",
            ValueType::Uuid => "uuid",
            ValueType::Timestamp => "timestamp",
            ValueType::Option(_) => "option",
            ValueType::Collection(collection) => collection_tag(collection.kind()),
            ValueType::Map(_) => "map",
            ValueType::Enum(_) => "enum",
            ValueType::Reference(_) => "reference",
            ValueType::Composite(key) => match self
                .types
                .composite(key, self.bounds(), self.storage())
                .map_err(|stop| self.read_stop(stop, path))?
                .ok_or(ReadStop::Fault("composite-declaration"))?
                .shape()
            {
                CompositeShape::Record(_) => "record",
                CompositeShape::Tuple(_) => "tuple",
                CompositeShape::Union(_) => "union",
            },
            ValueType::ClockReference => return Err(wrong_kind(path)),
            ValueType::Population(_) => return Err(ReadStop::Fault("population-already-read")),
        };
        // FSpec FR-181-AC-20: a Quantity is also read from its decimal form.
        let quantity_decimal = tag == "decimal"
            && matches!(
                declared,
                ValueType::Quantity(_)
                    | ValueType::BoundedQuantity(_)
                    | ValueType::CarriedQuantity(_)
            );
        if tag != wanted && !quantity_decimal {
            return Err(wrong_kind(path));
        }
        match declared {
            ValueType::Boolean | ValueType::Integer | ValueType::Int(_) => {
                closed(object, &["type", "value"], path)?;
                if matches!(declared, ValueType::Boolean) {
                    if !object["value"].is_boolean() {
                        return Err(wrong_kind_at(path, "value"));
                    }
                } else {
                    integer_text(&object["value"], path, "value", self.exec)?;
                }
                Ok(json!({wanted: object["value"]}))
            }
            ValueType::Rational(_) => {
                closed(object, &["type", "numerator", "denominator"], path)?;
                integer_text(&object["numerator"], path, "numerator", self.exec)?;
                integer_text(&object["denominator"], path, "denominator", self.exec)?;
                Ok(native_form(object, "rational"))
            }
            ValueType::Decimal(_) => {
                closed(object, &["type", "coefficient", "scale"], path)?;
                integer_text(&object["coefficient"], path, "coefficient", self.exec)?;
                integer_text(&object["scale"], path, "scale", self.exec)?;
                let mut value = native_form(object, "decimal");
                let _ = integer_text(&object["scale"], path, "scale", self.exec)?;
                value["scale"] = object["scale"].clone();
                Ok(value)
            }
            ValueType::Float(_) => {
                closed(object, &["type", "bits"], path)?;
                string_member(object, "bits", path)?;
                Ok(native_form(object, wanted))
            }
            ValueType::Text(_) | ValueType::String | ValueType::Uuid => {
                closed(object, &["type", "value"], path)?;
                string_member(object, "value", path)?;
                let kind = match declared {
                    ValueType::String => "string",
                    ValueType::Uuid => "uuid",
                    _ => "text",
                };
                Ok(json!({"kind": kind, "text": object["value"]}))
            }
            ValueType::Bytes | ValueType::JsonObject => {
                closed(object, &["type", "value"], path)?;
                let text = string_member(object, "value", path)?;
                if matches!(declared, ValueType::JsonObject) {
                    self.canonical_json_result(
                        text,
                        JsonObject::from_json_text(text, self.bounds(), self.storage()),
                        path,
                    )?;
                }
                Ok(json!({"kind": wanted, "text": object["value"]}))
            }
            ValueType::Timestamp => {
                closed(object, &["type", "nanoseconds"], path)?;
                integer_text(&object["nanoseconds"], path, "nanoseconds", self.exec)?;
                Ok(native_form(object, wanted))
            }
            ValueType::Option(payload) => {
                closed(object, &["type", "value"], path)?;
                if object["value"].is_null() {
                    Ok(json!({"absent": {}}))
                } else {
                    let value = self.oracle_canonical_child(
                        &object["value"],
                        payload,
                        path,
                        "value",
                        position,
                    )?;
                    Ok(json!({"present": value}))
                }
            }
            ValueType::Collection(collection) => {
                closed(object, &["type", "elements"], path)?;
                let values = self.oracle_canonical_elements(
                    &object["elements"],
                    collection.element(),
                    path,
                    "elements",
                    position,
                )?;
                Ok(json!({wanted: values}))
            }
            ValueType::Map(map) => {
                closed(object, &["type", "entries"], path)?;
                let entries = object["entries"]
                    .as_array()
                    .ok_or_else(|| wrong_kind_at(path, "entries"))?;
                let mut normalized = position.array(entries.len())?;
                path.push("entries");
                for (index, entry) in entries.iter().enumerate() {
                    path.push(&index.to_string());
                    let entry = identity_form::closed(entry, &["key", "value"], path)?;
                    let key = self.oracle_canonical_child(
                        &entry["key"],
                        map.key(),
                        path,
                        "key",
                        position,
                    )?;
                    let value = self.oracle_canonical_child(
                        &entry["value"],
                        map.values(),
                        path,
                        "value",
                        position,
                    )?;
                    normalized.push(json!({"key": key, "value": value}));
                    path.pop();
                }
                path.pop();
                Ok(json!({"map": normalized}))
            }
            ValueType::Enum(shape) => {
                closed(object, &["type", "name", "member"], path)?;
                let (name, members) = self.enum_cases(shape)?;
                let owner = members
                    .variants()
                    .next()
                    .ok_or(ReadStop::Fault("enum-has-members"))?
                    .owner();
                if object["name"] != declaration_form(owner)? {
                    return Err(wrong_kind_at(path, "name"));
                }
                Ok(json!({"variant": {"type": name, "case": object["member"]}}))
            }
            ValueType::Composite(key) => {
                self.oracle_canonical_composite(object, key, path, position)
            }
            ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_) => {
                if quantity_decimal {
                    closed(object, &["type", "coefficient", "scale", "unit"], path)?;
                    integer_text(&object["coefficient"], path, "coefficient", self.exec)?;
                    integer_text(&object["scale"], path, "scale", self.exec)?;
                    let unit = string_member(object, "unit", path)?;
                    let limits = fsl_foundation::identity_text::WireLimits::new(
                        self.bounds(),
                        self.storage(),
                    );
                    let unit = match crate::id_text::unit_from_text(unit, &limits)
                        .map_err(|stop| self.read_stop(stop, path))?
                    {
                        Some(crate::id_text::UnitSpelling::Declared(node)) => UnitId::Declared(node),
                        Some(crate::id_text::UnitSpelling::Compound(unit)) => unit,
                        None => return Err(wrong_kind_at(path, "unit")),
                    };
                    let unit = self
                        .unit_name(&unit)
                        .map_err(|stop| self.read_stop(stop, path))?
                        .ok_or_else(|| wrong_kind_at(path, "unit"))?;
                    return Ok(json!({"kind": "quantity", "unit": unit,
                        "magnitude": {"kind": "decimal", "coefficient": object["coefficient"], "scale": object["scale"]}}));
                }
                closed(object, &["type", "numerator", "denominator", "unit"], path)?;
                let unit = string_member(object, "unit", path)?;
                let limits = fsl_foundation::identity_text::WireLimits::new(
                    self.bounds(),
                    self.storage(),
                );
                let unit = match crate::id_text::unit_from_text(unit, &limits)
                    .map_err(|stop| self.read_stop(stop, path))?
                {
                    Some(crate::id_text::UnitSpelling::Declared(node)) => UnitId::Declared(node),
                    Some(crate::id_text::UnitSpelling::Compound(unit)) => unit,
                    None => return Err(wrong_kind_at(path, "unit")),
                };
                let unit = self
                    .unit_name(&unit)
                    .map_err(|stop| self.read_stop(stop, path))?
                    .ok_or_else(|| wrong_kind_at(path, "unit"))?;
                Ok(json!({"kind": "quantity", "unit": unit,
                    "magnitude": {"kind": "rational", "numerator": object["numerator"], "denominator": object["denominator"]}}))
            }
            ValueType::Reference(_) => self.canonical_reference(
                form,
                object,
                declared,
                path,
                &mut Position {
                    argument: position.argument,
                    next: node,
                    run: position.run,
                },
            ),
            ValueType::ClockReference => Err(wrong_kind(path)),
            ValueType::Population(_) => Err(ReadStop::Fault("population-already-read")),
        }
    }

    fn oracle_canonical_child(
        &self,
        form: &Json,
        declared: &ValueType,
        path: &mut Path,
        segment: &str,
        position: &mut Position,
    ) -> Result<Json, ReadStop> {
        path.push(segment);
        let value = self.oracle_canonical_input(form, declared, path, position);
        path.pop();
        value
    }

    fn oracle_canonical_elements(
        &self,
        form: &Json,
        declared: &ValueType,
        path: &mut Path,
        segment: &str,
        position: &mut Position,
    ) -> Result<Vec<Json>, ReadStop> {
        let values = form
            .as_array()
            .ok_or_else(|| wrong_kind_at(path, segment))?;
        path.push(segment);
        let mut normalized = position.array(values.len())?;
        for (index, value) in values.iter().enumerate() {
            normalized.push(self.oracle_canonical_child(
                value,
                declared,
                path,
                &index.to_string(),
                position,
            )?);
        }
        path.pop();
        Ok(normalized)
    }

    fn oracle_canonical_composite(
        &self,
        object: &Map<String, Json>,
        declared: &NodeKey,
        path: &mut Path,
        position: &mut Position,
    ) -> Result<Json, ReadStop> {
        let name = object.get("name").ok_or_else(|| {
            defect_below(Code::InvalidRuntimeInput, "missing-member", path, &["name"])
        })?;
        let mut declaration = None;
        for candidate in self.types.composites() {
            if !declaration_form(&candidate.key()).is_ok_and(|form| &form == name) {
                continue;
            }
            // Union declarations do not participate in composite
            // generalization, but an exact union type remains valid.
            let exact_union = candidate.key() == *declared
                && matches!(candidate.shape(), CompositeShape::Union(_));
            let conforms = if exact_union {
                true
            } else {
                self.types
                    .composite_conforms(
                        &candidate.key(),
                        declared,
                        self.bounds(),
                        self.storage(),
                    )
                    .map_err(|stop| self.read_stop(stop, path))?
            };
            if conforms {
                declaration = Some(candidate);
                break;
            }
        }
        let declaration = declaration.ok_or_else(|| wrong_kind_at(path, "name"))?;
        let legacy_name = declaration_name(declaration);
        match declaration.shape() {
            CompositeShape::Record(fields) => {
                closed(object, &["type", "name", "fields"], path)?;
                let entries = object["fields"]
                    .as_array()
                    .ok_or_else(|| wrong_kind_at(path, "fields"))?;
                if entries.len() != fields.len() {
                    return Err(defect_below(
                        Code::InvalidRuntimeInput,
                        "invalid-value",
                        path,
                        &["fields"],
                    ));
                }
                let mut normalized = Map::new();
                let parent = position.next.saturating_sub(1);
                position.charge(
                    parent,
                    filament_semantic_value::supplied_stop::SuppliedEvent::ChildScheduling,
                    entries.len(),
                )?;
                path.push("fields");
                for (index, (entry, field)) in entries.iter().zip(fields).enumerate() {
                    path.push(&index.to_string());
                    let entry = identity_form::closed(entry, &["name", "value"], path)?;
                    if let Some(name) = entry["name"].as_str() {
                        position.charge(
                            parent,
                            filament_semantic_value::supplied_stop::SuppliedEvent::DescriptorQuery,
                            name.len(),
                        )?;
                    }
                    if entry["name"].as_str() != Some(field.name()) {
                        return Err(defect_below(
                            Code::InvalidRuntimeInput,
                            "invalid-value",
                            path,
                            &["name"],
                        ));
                    }
                    let value = match (field.presence(), entry["value"].is_null()) {
                        (Presence::Optional, true) => json!({"absent": {}}),
                        (presence, _) => {
                            let value = self.oracle_canonical_child(
                                &entry["value"],
                                field.value_type(),
                                path,
                                "value",
                                position,
                            )?;
                            if presence == Presence::Optional {
                                json!({"present": value})
                            } else {
                                value
                            }
                        }
                    };
                    normalized.insert(field.name().to_owned(), value);
                    path.pop();
                }
                path.pop();
                Ok(json!({"record": {"type": legacy_name, "fields": normalized}}))
            }
            CompositeShape::Tuple(positions) => {
                closed(object, &["type", "name", "components"], path)?;
                let values = self.oracle_canonical_positions(
                    &object["components"],
                    positions,
                    path,
                    position,
                )?;
                Ok(json!({"tuple": {"type": legacy_name, "components": values}}))
            }
            CompositeShape::Union(members) => {
                closed(object, &["type", "name", "member", "components"], path)?;
                let name = string_member(object, "member", path)?;
                let member = members
                    .iter()
                    .find(|member| member.identifier() == name)
                    .ok_or_else(|| {
                        defect_below(
                            Code::InvalidRuntimeInput,
                            "invalid-value",
                            path,
                            &["member"],
                        )
                    })?;
                let values = self.oracle_canonical_positions(
                    &object["components"],
                    member.positions(),
                    path,
                    position,
                )?;
                if values.is_empty() {
                    Ok(json!({"variant": {"type": legacy_name, "case": name}}))
                } else {
                    Ok(
                        json!({"variant": {"type": legacy_name, "case": name, "components": values}}),
                    )
                }
            }
        }
    }

    fn oracle_canonical_positions(
        &self,
        form: &Json,
        positions: &[ValueType],
        path: &mut Path,
        position: &mut Position,
    ) -> Result<Vec<Json>, ReadStop> {
        let values = form
            .as_array()
            .ok_or_else(|| wrong_kind_at(path, "components"))?;
        if values.len() != positions.len() {
            return Err(defect_below(
                Code::InvalidRuntimeInput,
                "invalid-value",
                path,
                &["components"],
            ));
        }
        path.push("components");
        let mut normalized = position.array(values.len())?;
        for (index, (value, declared)) in values.iter().zip(positions).enumerate() {
            normalized.push(self.oracle_canonical_child(
                value,
                declared,
                path,
                &index.to_string(),
                position,
            )?);
        }
        path.pop();
        Ok(normalized)
    }
}
