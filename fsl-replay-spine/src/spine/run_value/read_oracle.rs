// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prior recursive reader, used only on bounded fixtures.
use super::*;
impl Forms<'_> {
    pub(super) fn oracle_read_at(
        &self,
        form: &Json,
        value_type: &ValueType,
        path: &mut Path,
    ) -> Result<Value, ReadStop> {
        let Some(object) = form.as_object() else {
            return Err(defect(Code::InvalidRuntimeInput, "wrong-value-kind", path));
        };
        match value_type {
            ValueType::Boolean => {
                let payload = tagged(object, "boolean", path)?;
                match payload.as_bool() {
                    Some(held) => Ok(Value::Boolean(held)),
                    None => Err(wrong_kind_at(path, "boolean")),
                }
            }
            ValueType::Integer | ValueType::Int(_) => {
                let payload = tagged(object, "integer", path)?;
                let integer = integer_text(payload, path, "integer", self.exec)?;
                self.leaf(Value::Integer(integer), value_type, path)
            }
            ValueType::Rational(_) => {
                let rational = rational_object(object, path, self.exec)?;
                self.leaf(Value::Rational(rational), value_type, path)
            }
            ValueType::Decimal(_) => {
                let decimal = decimal_object(object, path, self.exec)?;
                self.leaf(Value::Decimal(decimal), value_type, path)
            }
            ValueType::Float(float) => {
                let (kind, digits) = match float.width() {
                    IeeeWidth::Binary32 => ("float32", 8),
                    IeeeWidth::Binary64 => ("float64", 16),
                };
                native(object, kind, &["bits"], path)?;
                let text = string_member(object, "bits", path)?;
                let invalid = || defect(Code::InvalidRuntimeInput, "invalid-value", path);
                if text.len() != digits
                    || !text
                        .bytes()
                        .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
                {
                    return Err(invalid());
                }
                let bits = u64::from_str_radix(text, 16).map_err(|_| invalid())?;
                let value = match float.width() {
                    IeeeWidth::Binary32 => {
                        IeeeValue::binary32(u32::try_from(bits).map_err(|_| invalid())?)
                    }
                    IeeeWidth::Binary64 => IeeeValue::binary64(bits),
                };
                self.leaf(Value::Float(value), value_type, path)
            }
            ValueType::String => {
                native(object, "string", &["text"], path)?;
                Value::string(
                    string_member(object, "text", path)?,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                )
                .map_err(|stop| self.read_stop(stop, path))
            }
            ValueType::Bytes => {
                native(object, "bytes", &["text"], path)?;
                let text = string_member(object, "text", path)?;
                let bytes = read_bytes(text)
                    .ok_or_else(|| defect(Code::InvalidRuntimeInput, "invalid-value", path))?;
                Value::bytes(&bytes, self.exec.bounds(), self.exec.storage().budget())
                    .map_err(|stop| self.read_stop(stop, path))
            }
            ValueType::JsonObject => {
                native(object, "json_object", &["text"], path)?;
                let text = string_member(object, "text", path)?;
                let json = JsonObject::from_json_text(
                    text,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                )
                    .map(Value::JsonObject)
                    .map_err(|_| defect(Code::InvalidRuntimeInput, "invalid-value", path))?;
                self.leaf(json, value_type, path)
            }
            ValueType::Text(declared) => {
                native(object, "text", &["text"], path)?;
                let text = string_member(object, "text", path)?;
                let payload = TextPayload::construct(
                    text,
                    None,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                )
                .map_err(|stop| self.read_stop(stop, path))?;
                match filament_exact::admit_text(
                    &payload,
                    declared,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                ) {
                    filament_exact::Outcome::Completed(text) => Ok(Value::Text(text)),
                    filament_exact::Outcome::Stopped(stop) => Err(self.read_stop(stop, path)),
                }
            }
            ValueType::Option(payload) => self.oracle_read_option(object, payload, path),
            ValueType::Collection(collection) => {
                self.oracle_read_collection(object, collection, path)
            }
            ValueType::Enum(shape) => self.read_enum(object, shape, path),
            ValueType::Composite(key) => self.oracle_read_composite(object, key, path),
            ValueType::Uuid => {
                native(object, "uuid", &["text"], path)?;
                filament_exact::Uuid::from_canonical_text(string_member(object, "text", path)?)
                    .map(Value::Uuid)
                    .map_err(|_| defect(Code::InvalidRuntimeInput, "invalid-value", path))
            }
            ValueType::Timestamp => {
                native(object, "timestamp", &["nanoseconds"], path)?;
                filament_exact::Timestamp::from_canonical_text(string_member(
                    object,
                    "nanoseconds",
                    path,
                )?, self.exec.bounds(), self.exec.storage().budget())
                .map(Value::Timestamp)
                .map_err(|_| defect(Code::InvalidRuntimeInput, "invalid-value", path))
            }
            ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_) => self.read_quantity(object, value_type, path),
            ValueType::Reference(declared) => self.read_reference(object, declared, path),
            ValueType::ClockReference => {
                Err(defect(Code::InvalidRuntimeInput, "wrong-value-kind", path))
            }
            ValueType::Population(_) => self.read_population(object, path),
            ValueType::Map(map_type) => self.oracle_read_map(object, map_type, path),
        }
    }

    fn oracle_read_option(
        &self,
        object: &Map<String, Json>,
        payload: &ValueType,
        path: &mut Path,
    ) -> Result<Value, ReadStop> {
        if object.contains_key("absent") {
            let absent = tagged(object, "absent", path)?;
            expect_empty_object(absent, path, "absent")?;
            let payload = payload
                .checked_copy(self.exec.bounds(), self.exec.storage().budget())
                .map_err(|stop| self.read_stop(stop, path))?;
            return match OptionValue::construct_admitted(
                payload,
                None,
                self.exec.bounds(),
                self.exec.storage().budget(),
            ) {
                filament_exact::Outcome::Completed(value) => Ok(value),
                filament_exact::Outcome::Stopped(stop) => Err(self.read_stop(stop, path)),
            };
        }
        let present = tagged(object, "present", path)?;
        let value = self.oracle_read_member(present, payload, path, "present")?;
        let payload = payload
            .checked_copy(self.exec.bounds(), self.exec.storage().budget())
            .map_err(|stop| self.read_stop(stop, path))?;
        match OptionValue::construct_admitted(
            payload,
            Some(value),
            self.exec.bounds(),
            self.exec.storage().budget(),
        ) {
            filament_exact::Outcome::Completed(value) => Ok(value),
            filament_exact::Outcome::Stopped(stop) => Err(self.read_stop(stop, path)),
        }
    }

    fn oracle_read_member(
        &self,
        form: &Json,
        value_type: &ValueType,
        path: &mut Path,
        segment: &str,
    ) -> Result<Value, ReadStop> {
        path.push(segment);
        let read = self.oracle_read_at(form, value_type, path);
        path.pop();
        read
    }

    fn oracle_read_collection(
        &self,
        object: &Map<String, Json>,
        collection: &CollectionType,
        path: &mut Path,
    ) -> Result<Value, ReadStop> {
        let tag = tag_of(object).ok_or_else(|| wrong_kind(path))?;
        if crate::spine::run_value::collection_kind(tag) != Some(collection.kind()) {
            return Err(wrong_kind(path));
        }
        let tag = collection_tag(collection.kind());
        let payload = tagged(object, tag, path)?;
        let Some(items) = payload.as_array() else {
            return Err(wrong_kind_at(path, tag));
        };
        if let Some(bound) = collection.bound() {
            if let Some(violation) = bound.violation(filament_exact::length_amount(items.len())) {
                return Err(defect(
                    Code::CardinalityOutOfBound,
                    violation.as_str(),
                    path,
                ));
            }
        }
        path.push(tag);
        let mut elements = Vec::with_capacity(items.len());
        for (index, item) in items.iter().enumerate() {
            elements.push(self.oracle_read_member(
                item,
                collection.element(),
                path,
                &index.to_string(),
            )?);
        }
        path.pop();
        let kind = collection.kind();
        if kind.is_unique() {
            if let Some(later) = first_duplicate(
                &elements,
                self.exec.bounds(),
                self.exec.storage().budget(),
            )
            .map_err(|stop| self.read_stop(stop, path))?
            {
                path.push(tag);
                path.push(&later.to_string());
                let found = defect(Code::InvalidRuntimeInput, "duplicate-member", path);
                path.pop();
                path.pop();
                return Err(found);
            }
        }
        match kind {
            CollectionKind::Sequence | CollectionKind::OrderedSet => {
                match filament_exact::form_collection(
                    collection,
                    elements,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                ) {
                    filament_exact::Outcome::Completed(value) => Ok(value),
                    filament_exact::Outcome::Stopped(stop) => Err(self.read_stop(stop, path)),
                }
            }
            CollectionKind::Set | CollectionKind::Bag => {
                match filament_exact::form_grouped(
                    collection,
                    elements,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                ) {
                    filament_exact::Outcome::Completed(value) => Ok(value),
                    filament_exact::Outcome::Stopped(stop) => Err(self.read_stop(stop, path)),
                }
            }
        }
    }

    fn oracle_read_map(
        &self,
        object: &Map<String, Json>,
        map_type: &MapType,
        path: &mut Path,
    ) -> Result<Value, ReadStop> {
        let payload = tagged(object, "map", path)?;
        let Some(items) = payload.as_array() else {
            return Err(wrong_kind_at(path, "map"));
        };
        if let Some(bound) = map_type.bound() {
            if let Some(violation) = bound.violation(filament_exact::length_amount(items.len())) {
                return Err(defect(
                    Code::CardinalityOutOfBound,
                    violation.as_str(),
                    path,
                ));
            }
        }
        path.push("map");
        let result = (|| {
            let mut entries = Vec::with_capacity(items.len());
            for (index, item) in items.iter().enumerate() {
                path.push(&index.to_string());
                let Some(entry) = item.as_object() else {
                    return Err(wrong_kind(path));
                };
                if let Some(extra) = entry
                    .keys()
                    .find(|name| name.as_str() != "key" && name.as_str() != "value")
                {
                    path.push(extra);
                    let found = defect(Code::InvalidRuntimeInput, "unknown-member", path);
                    path.pop();
                    return Err(found);
                }
                if !entry.contains_key("key") || !entry.contains_key("value") {
                    return Err(defect(Code::InvalidRuntimeInput, "missing-member", path));
                }
                path.push("key");
                let key = self.oracle_read_at(&entry["key"], map_type.key(), path);
                path.pop();
                let key = key?;
                path.push("value");
                let value = self.oracle_read_at(&entry["value"], map_type.values(), path);
                path.pop();
                let value = value?;
                entries.push((key, value));
                path.pop();
            }
            filament_exact::from_admitted_map(
                map_type
                    .checked_copy(self.exec.bounds(), self.exec.storage().budget())
                    .map_err(|stop| self.read_stop(stop, path))?,
                entries,
                self.exec.bounds(),
                self.exec.storage().budget(),
            )
            .map_err(|stop| match stop {
                filament_exact::Stop::Semantic(filament_exact::SemanticStop::Construction(
                    refusal,
                )) => match (refusal.component, refusal.cause) {
                    (
                        filament_exact::Component::Element(index),
                        filament_exact::ConstructionCause::DuplicateMember,
                    ) => {
                        path.push(&index.to_string());
                        path.push("key");
                        let found = defect(Code::InvalidRuntimeInput, "duplicate-member", path);
                        path.pop();
                        path.pop();
                        found
                    }
                    _ => defect(Code::InvalidRuntimeInput, "invalid-value", path),
                },
                other => self.read_stop(other, path),
            })
        })();
        path.pop();
        result
    }

    fn oracle_read_composite(
        &self,
        object: &Map<String, Json>,
        declared: &NodeKey,
        path: &mut Path,
    ) -> Result<Value, ReadStop> {
        let tag = tag_of(object).ok_or_else(|| wrong_kind(path))?;
        let declaration = self
            .types
            .composite(declared, self.exec.bounds(), self.exec.storage().budget())
            .map_err(|stop| self.read_stop(stop, path))?
            .ok_or(ReadStop::Fault("composite-declaration"))?;
        let wanted = match declaration.shape() {
            CompositeShape::Record(_) => "record",
            CompositeShape::Tuple(_) => "tuple",
            CompositeShape::Union(_) => "variant",
        };
        // A descendant of a record or tuple type conforms; the form names it.
        let tagged_payload = tagged(object, tag, path).map_err(|_| wrong_kind(path))?;
        if tag != wanted {
            return Err(wrong_kind(path));
        }
        let Some(payload) = tagged_payload.as_object() else {
            return Err(wrong_kind_at(path, tag));
        };
        match declaration.shape() {
            CompositeShape::Record(_) => self.oracle_read_record(payload, declared, path),
            CompositeShape::Tuple(_) => self.oracle_read_tuple(payload, declared, path),
            CompositeShape::Union(_) => self.oracle_read_union(payload, declared, path),
        }
    }

    fn oracle_read_record(
        &self,
        payload: &Map<String, Json>,
        declared: &NodeKey,
        path: &mut Path,
    ) -> Result<Value, ReadStop> {
        let own = self.named_declaration(payload, declared, path, "record")?;
        let Some(CompositeShape::Record(fields)) = self
            .types
            .composite(&own, self.exec.bounds(), self.exec.storage().budget())
            .map_err(|stop| self.read_stop(stop, path))?
            .map(filament_semantic_value::declaration::CompositeDeclaration::shape)
        else {
            return Err(wrong_kind_at2(path, "record", "type"));
        };
        let fields_form = payload
            .get("fields")
            .ok_or_else(|| missing_member_at(path, "record"))?;
        if payload.len() != 2 {
            return Err(unknown_member_at(
                path,
                "record",
                payload,
                &["type", "fields"],
            ));
        }
        let Some(members) = fields_form.as_object() else {
            return Err(wrong_kind_at2(path, "record", "fields"));
        };
        path.push("record");
        path.push("fields");
        let result = (|| {
            if fields
                .iter()
                .any(|field| !members.contains_key(field.name()))
            {
                return Err(defect(Code::InvalidRuntimeInput, "missing-member", path));
            }
            if let Some(extra) = members
                .keys()
                .find(|name| !fields.iter().any(|field| field.name() == name.as_str()))
            {
                path.push(extra);
                let found = defect(Code::InvalidRuntimeInput, "unknown-member", path);
                path.pop();
                return Err(found);
            }
            let mut slots = Vec::with_capacity(fields.len());
            for field in fields {
                let form = &members[field.name()];
                let slot = match field.presence() {
                    Presence::Required => FieldValue::Present(self.oracle_read_member(
                        form,
                        field.value_type(),
                        path,
                        field.name(),
                    )?),
                    Presence::Optional => {
                        path.push(field.name());
                        let slot = self.oracle_read_optional_field(form, field.value_type(), path);
                        path.pop();
                        slot?
                    }
                };
                slots.push((field.name(), slot));
            }
            self.types
                .record(
                    own.clone(),
                    slots,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                )
                .map_err(|_| defect(Code::InvalidRuntimeInput, "invalid-value", path))
        })();
        path.pop();
        path.pop();
        result
    }

    fn oracle_read_optional_field(
        &self,
        form: &Json,
        value_type: &ValueType,
        path: &mut Path,
    ) -> Result<FieldValue, ReadStop> {
        let Some(object) = form.as_object() else {
            return Err(wrong_kind(path));
        };
        if object.contains_key("absent") {
            let absent = tagged(object, "absent", path)?;
            expect_empty_object(absent, path, "absent")?;
            return Ok(FieldValue::Absent);
        }
        let present = tagged(object, "present", path)?;
        Ok(FieldValue::Present(self.oracle_read_member(
            present, value_type, path, "present",
        )?))
    }

    fn oracle_read_tuple(
        &self,
        payload: &Map<String, Json>,
        declared: &NodeKey,
        path: &mut Path,
    ) -> Result<Value, ReadStop> {
        let own = self.named_declaration(payload, declared, path, "tuple")?;
        let Some(CompositeShape::Tuple(positions)) = self
            .types
            .composite(&own, self.exec.bounds(), self.exec.storage().budget())
            .map_err(|stop| self.read_stop(stop, path))?
            .map(filament_semantic_value::declaration::CompositeDeclaration::shape)
        else {
            return Err(wrong_kind_at2(path, "tuple", "type"));
        };
        let components = payload
            .get("components")
            .ok_or_else(|| missing_member_at(path, "tuple"))?;
        if payload.len() != 2 {
            return Err(unknown_member_at(
                path,
                "tuple",
                payload,
                &["type", "components"],
            ));
        }
        let Some(items) = components.as_array() else {
            return Err(wrong_kind_at2(path, "tuple", "components"));
        };
        path.push("tuple");
        path.push("components");
        let result = (|| {
            if items.len() != positions.len() {
                return Err(defect(Code::InvalidRuntimeInput, "invalid-value", path));
            }
            let mut values = Vec::with_capacity(items.len());
            for (index, (item, position)) in items.iter().zip(positions).enumerate() {
                values.push(self.oracle_read_member(item, position, path, &index.to_string())?);
            }
            self.types
                .tuple(
                    own.clone(),
                    values,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                )
                .map_err(|_| defect(Code::InvalidRuntimeInput, "invalid-value", path))
        })();
        path.pop();
        path.pop();
        result
    }

    fn oracle_read_union(
        &self,
        payload: &Map<String, Json>,
        declared: &NodeKey,
        path: &mut Path,
    ) -> Result<Value, ReadStop> {
        let own = self.named_declaration(payload, declared, path, "variant")?;
        let case = string_member_of(payload, "case", path, "variant")?;
        let (_, member) = self
            .types
            .union_member_named(
                &own,
                case,
                self.exec.bounds(),
                self.exec.storage().budget(),
            )
            .map_err(|stop| self.read_stop(stop, path))?
            .ok_or_else(|| invalid_at2(path, "variant", "case"))?;
        let positions = member.positions();
        let Some(binding) = member.member() else {
            return Err(ReadStop::Fault("union-member-is-sealed"));
        };
        let variant = binding.variant().clone();
        let components = payload.get("components");
        let extra = payload
            .keys()
            .find(|name| !["type", "case", "components"].contains(&name.as_str()));
        if let Some(extra) = extra {
            path.push("variant");
            path.push(extra);
            let found = defect(Code::InvalidRuntimeInput, "unknown-member", path);
            path.pop();
            path.pop();
            return Err(found);
        }
        let items: &[Json] = match (components, positions.is_empty()) {
            (None, true) => &[],
            (None, false) => return Err(missing_member_at(path, "variant")),
            (Some(_), true) => {
                path.push("variant");
                path.push("components");
                let found = defect(Code::InvalidRuntimeInput, "unknown-member", path);
                path.pop();
                path.pop();
                return Err(found);
            }
            (Some(components), false) => components
                .as_array()
                .map(Vec::as_slice)
                .ok_or_else(|| wrong_kind_at2(path, "variant", "components"))?,
        };
        path.push("variant");
        path.push("components");
        let result = (|| {
            if items.len() != positions.len() {
                return Err(defect(Code::InvalidRuntimeInput, "invalid-value", path));
            }
            let mut values = Vec::with_capacity(items.len());
            for (index, (item, position)) in items.iter().zip(positions).enumerate() {
                values.push(self.oracle_read_member(item, position, path, &index.to_string())?);
            }
            self.types
                .union(
                    own.clone(),
                    variant.clone(),
                    values,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                )
                .map_err(|_| defect(Code::InvalidRuntimeInput, "invalid-value", path))
        })();
        path.pop();
        path.pop();
        result
    }
}
