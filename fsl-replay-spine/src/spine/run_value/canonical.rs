// SPDX-License-Identifier: AGPL-3.0-or-later
//! The canonical run boundary adapts structural JSON to the existing typed
//! admissions. Numeric, membership and object-world decisions remain theirs.

use super::*;
use ix_trace_rs::implements;

struct Conversion<'a> {
    exec: &'a Exec<'a>,
    storage: filament_exact::StorageLease,
}

impl<'a> Conversion<'a> {
    fn new(exec: &'a Exec<'a>) -> Result<Self, ReadStop> {
        exec.bounds()
            .poll()
            .map_err(|stop| Self::stopped(exec, stop))?;
        let storage = exec
            .storage()
            .budget()
            .reserve(0)
            .map_err(|stop| Self::stopped(exec, stop))?;
        Ok(Self { exec, storage })
    }

    fn stopped(exec: &Exec, stop: Stop) -> ReadStop {
        ReadStop::Refusal(super::super::call::stop_refusal(exec, stop))
    }

    fn capacity_stop(&self) -> ReadStop {
        Self::stopped(
            self.exec,
            Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            }),
        )
    }

    fn reserve(&mut self, bytes: usize) -> Result<(), ReadStop> {
        self.exec
            .bounds()
            .poll()
            .map_err(|stop| Self::stopped(self.exec, stop))?;
        let total = u64::try_from(bytes)
            .ok()
            .and_then(|bytes| self.storage.bytes().checked_add(bytes))
            .ok_or_else(|| self.capacity_stop())?;
        self.storage
            .resize(total)
            .map_err(|stop| Self::stopped(self.exec, stop))
    }

    fn preflight(&mut self, form: &Json) -> Result<(), ReadStop> {
        self.reserve(std::mem::size_of::<Json>())?;
        if let Some(object) = form.as_object() {
            for (name, value) in object {
                self.reserve(name.len())?;
                if let Some(text) = value.as_str() {
                    self.reserve(text.len())?;
                }
            }
        }
        Ok(())
    }

    fn array(&mut self, length: usize) -> Result<Vec<Json>, ReadStop> {
        let bytes = self.reserve_slots::<Json>(length)?;
        let mut values = Vec::new();
        values
            .try_reserve_exact(length)
            .map_err(|_| self.allocation_stop(bytes))?;
        Ok(values)
    }

    fn reserve_slots<T>(&mut self, length: usize) -> Result<usize, ReadStop> {
        let bytes = length
            .checked_mul(std::mem::size_of::<T>())
            .ok_or_else(|| self.capacity_stop())?;
        self.reserve(bytes)?;
        Ok(bytes)
    }

    fn allocation_stop(&self, bytes: usize) -> ReadStop {
        Self::stopped(
            self.exec,
            Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: bytes,
            }),
        )
    }

    fn copied_selector(&mut self, value: &Json) -> Result<Json, ReadStop> {
        let mut pending = Vec::new();
        let bytes = self.reserve_slots::<&Json>(1)?;
        pending
            .try_reserve_exact(1)
            .map_err(|_| self.allocation_stop(bytes))?;
        pending.push(value);
        while let Some(value) = pending.pop() {
            self.reserve(std::mem::size_of::<Json>())?;
            let children = match value {
                Json::Array(values) => values.len(),
                Json::Object(values) => values.len(),
                _ => 0,
            };
            let needed = children.saturating_sub(pending.capacity() - pending.len());
            if needed != 0 {
                let bytes = self.reserve_slots::<&Json>(needed)?;
                pending
                    .try_reserve_exact(children)
                    .map_err(|_| self.allocation_stop(bytes))?;
            }
            match value {
                Json::String(text) => self.reserve(text.len())?,
                Json::Array(values) => pending.extend(values),
                Json::Object(values) => {
                    for (name, value) in values {
                        self.reserve(name.len())?;
                        pending.push(value);
                    }
                }
                Json::Null | Json::Bool(_) | Json::Number(_) => {}
            }
        }
        Ok(clone_node_json(value))
    }
}

#[cfg(test)]
mod canonical_oracle;
#[cfg(test)]
mod conversion_stack_tests;
#[cfg(test)]
mod numeric_owner_tests;

/// Completed forms must also be disposed iteratively when a later sibling refuses.
struct ConvertedJson(Json);

impl ConvertedJson {
    fn take(&mut self) -> Json {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ConvertedJson {
    fn drop(&mut self) {
        fsl_foundation::node_wire::discard_node_json(self.take());
    }
}

enum CanonicalNode<'a> {
    Value(&'a Json, &'a ValueType, ReadEdge<'a>),
    Entry(&'a Json, &'a MapType, usize),
    Field(
        &'a Json,
        &'a filament_semantic_value::declaration::FieldDeclaration,
        usize,
    ),
}

enum CanonicalBuild<'a> {
    Present,
    Collection(&'static str, Vec<Json>),
    Map(Vec<Json>),
    Entry,
    Field(Presence),
    Record(
        String,
        &'a [filament_semantic_value::declaration::FieldDeclaration],
    ),
    Tuple(String, Vec<Json>),
    Union(String, &'a str, Vec<Json>),
}

struct CanonicalFrame<'a> {
    base: usize,
    build: CanonicalBuild<'a>,
}

struct CanonicalValues<'a, 'f, 'p, 'c> {
    forms: &'a Forms<'f>,
    path: &'p mut Path,
    conversion: &'p mut Conversion<'c>,
}

impl<'a> fsl_foundation::walk::Fold for CanonicalValues<'a, '_, '_, '_> {
    type Node = CanonicalNode<'a>;
    type Frame = CanonicalFrame<'a>;
    type Out = ConvertedJson;
    type Err = ReadStop;

    #[implements("FR-650-AC-11", "FR-650-AC-13", "FR-650-AC-20")]
    fn enter(
        &mut self,
        node: Self::Node,
        kids: &mut fsl_foundation::walk::Kids<'_, '_, Self::Node>,
    ) -> Result<fsl_foundation::walk::Entered<Self::Frame, ConvertedJson>, ReadStop> {
        use fsl_foundation::walk::Entered;
        let base = self.path.0.len();
        let build = match node {
            CanonicalNode::Value(form, declared, edge) => {
                edge.push(self.path);
                return self.forms.canonical_value(
                    form,
                    declared,
                    self.path,
                    self.conversion,
                    kids,
                    base,
                );
            }
            CanonicalNode::Entry(form, map, index) => {
                self.path.push(&index.to_string());
                let entry = identity_form::closed(form, &["key", "value"], self.path)?;
                kids.push(CanonicalNode::Value(
                    &entry["key"],
                    map.key(),
                    ReadEdge::Name("key"),
                ));
                kids.push(CanonicalNode::Value(
                    &entry["value"],
                    map.values(),
                    ReadEdge::Name("value"),
                ));
                CanonicalBuild::Entry
            }
            CanonicalNode::Field(form, field, index) => {
                self.path.push(&index.to_string());
                let entry = identity_form::closed(form, &["name", "value"], self.path)?;
                self.conversion.reserve(field.name().len())?;
                if entry["name"].as_str() != Some(field.name()) {
                    return Err(defect_below(
                        Code::InvalidRuntimeInput,
                        "invalid-value",
                        self.path,
                        &["name"],
                    ));
                }
                if field.presence() == Presence::Optional && entry["value"].is_null() {
                    self.path.0.truncate(base);
                    return Ok(Entered::Done(ConvertedJson(single(
                        "absent",
                        Json::Object(Map::new()),
                    ))));
                }
                kids.push(CanonicalNode::Value(
                    &entry["value"],
                    field.value_type(),
                    ReadEdge::Name("value"),
                ));
                CanonicalBuild::Field(field.presence())
            }
        };
        Ok(Entered::Open(CanonicalFrame { base, build }))
    }

    #[implements("FR-650-AC-11", "FR-650-AC-13")]
    fn exit(
        &mut self,
        frame: Self::Frame,
        kids: &mut [ConvertedJson],
    ) -> Result<ConvertedJson, ReadStop> {
        let value = match frame.build {
            CanonicalBuild::Present => single("present", kids[0].take()),
            CanonicalBuild::Field(presence) => {
                let value = kids[0].take();
                if presence == Presence::Optional {
                    single("present", value)
                } else {
                    value
                }
            }
            CanonicalBuild::Collection(tag, mut values) => {
                values.extend(kids.iter_mut().map(ConvertedJson::take));
                single(tag, Json::Array(values))
            }
            CanonicalBuild::Map(mut values) => {
                values.extend(kids.iter_mut().map(ConvertedJson::take));
                single("map", Json::Array(values))
            }
            CanonicalBuild::Entry => pair([("key", kids[0].take()), ("value", kids[1].take())]),
            CanonicalBuild::Record(name, fields) => {
                let members = fields
                    .iter()
                    .zip(kids)
                    .map(|(field, value)| (field.name().to_owned(), value.take()))
                    .collect();
                single(
                    "record",
                    pair([
                        ("type", Json::String(name.to_owned())),
                        ("fields", Json::Object(members)),
                    ]),
                )
            }
            CanonicalBuild::Tuple(name, mut values) => {
                values.extend(kids.iter_mut().map(ConvertedJson::take));
                single(
                    "tuple",
                    pair([
                        ("type", Json::String(name.to_owned())),
                        ("components", Json::Array(values)),
                    ]),
                )
            }
            CanonicalBuild::Union(name, case, mut values) => {
                values.extend(kids.iter_mut().map(ConvertedJson::take));
                let mut payload = Map::from_iter([
                    ("type".to_owned(), Json::String(name.to_owned())),
                    ("case".to_owned(), Json::String(case.to_owned())),
                ]);
                if !values.is_empty() {
                    payload.insert("components".to_owned(), Json::Array(values));
                }
                single("variant", Json::Object(payload))
            }
        };
        self.path.0.truncate(frame.base);
        Ok(ConvertedJson(value))
    }
}

impl Forms<'_> {
    /// Read a canonical FR-181 member under the selected declaration.
    ///
    /// # Errors
    /// The original typed input or route refusal.
    pub fn read_canonical(
        &self,
        form: &Json,
        declared: &ValueType,
    ) -> Result<Value, ReadStop> {
        self.read_canonical_with_form(form, declared)
            .map(|(value, normalized)| {
                fsl_foundation::node_wire::discard_node_json(normalized);
                value
            })
    }

    /// The value a canonical `form` spells, with the native form it was read
    /// as, which a later check of the value locates its pointer through.
    #[implements("FR-650-AC-25")]
    pub(crate) fn read_canonical_with_form(
        &self,
        form: &Json,
        declared: &ValueType,
    ) -> Result<(Value, Json), ReadStop> {
        let mut conversion = Conversion::new(self.exec)?;
        let mut normalized = ConvertedJson(self.canonical_input(
            form,
            declared,
            &mut Path::new(),
            &mut conversion,
        )?);
        self.bounds()
            .poll()
            .map_err(|stop| Conversion::stopped(self.exec, stop))?;
        let value = self
            .read(&normalized.0, declared)
            .map_err(|stop| match stop {
                ReadStop::Defect(mut defect) => {
                    defect.path = canonical_pointer(form, &normalized.0, &defect.path);
                    ReadStop::Defect(defect)
                }
                fault @ ReadStop::Fault(_) => fault,
                refusal @ ReadStop::Refusal(_) => refusal,
            })?;
        Ok((value, normalized.take()))
    }

    #[ix_trace_rs::string_edge]
    #[implements("FR-650-AC-11", "FR-650-AC-13", "FR-650-AC-20")]
    fn canonical_input(
        &self,
        form: &Json,
        declared: &ValueType,
        path: &mut Path,
        conversion: &mut Conversion<'_>,
    ) -> Result<Json, ReadStop> {
        use fsl_foundation::walk::{fold_reserved, ReservationRefusal, StorageReservation};

        let base = path.0.len();
        let exec = conversion.exec;
        let mut reservation = StorageReservation::new(exec.bounds(), exec.storage().budget());
        let result = fold_reserved(
            &mut CanonicalValues {
                forms: self,
                path,
                conversion,
            },
            CanonicalNode::Value(form, declared, ReadEdge::Root),
            &mut reservation,
        );
        path.0.truncate(base);
        match result {
            Ok(result) => result.map(|mut out| out.take()),
            Err(ReservationRefusal::Allocation { requested }) => {
                Err(conversion.allocation_stop(requested))
            }
            Err(ReservationRefusal::Denied { .. }) => match reservation.take_stop() {
                Some(stop) => Err(Conversion::stopped(exec, stop)),
                None => Err(ReadStop::Fault("canonical-reservation-retains-stop")),
            },
        }
    }

    #[implements("FR-650-AC-13", "FR-650-AC-20")]
    fn canonical_value<'s>(
        &'s self,
        form: &'s Json,
        declared: &'s ValueType,
        path: &mut Path,
        conversion: &mut Conversion<'_>,
        kids: &mut fsl_foundation::walk::Kids<'_, '_, CanonicalNode<'s>>,
        base: usize,
    ) -> Result<fsl_foundation::walk::Entered<CanonicalFrame<'s>, ConvertedJson>, ReadStop> {
        let mut plan = None;
        let leaf = (|| {
            conversion.preflight(form)?;
            if matches!(declared, ValueType::Population(_)) {
                // A tagged canonical value or a non-object is another kind than the
                // Population selection (FR-650: a form of another kind, or a `type`
                // naming another declaration, is wrong-value-kind).
                if !form.is_object() || form.get("type").is_some() {
                    return Err(wrong_kind(path));
                }
                identity_form::closed(form, &["population"], path)?;
                return Ok(single(
                    "population",
                    conversion.copied_selector(&form["population"])?,
                ));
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
                        Ok(single("absent", Json::Object(Map::new())))
                    } else {
                        kids.push(CanonicalNode::Value(
                            &object["value"],
                            payload,
                            ReadEdge::Name("value"),
                        ));
                        plan = Some(CanonicalBuild::Present);
                        Ok(Json::Null)
                    }
                }
                ValueType::Collection(collection) => {
                    closed(object, &["type", "elements"], path)?;
                    let values = object["elements"]
                        .as_array()
                        .ok_or_else(|| wrong_kind_at(path, "elements"))?;
                    path.push("elements");
                    let reserved = conversion.array(values.len())?;
                    kids.extend(values.iter().enumerate().map(|(index, value)| {
                        CanonicalNode::Value(value, collection.element(), ReadEdge::Index(index))
                    }));
                    plan = Some(CanonicalBuild::Collection(
                        collection_tag(collection.kind()),
                        reserved,
                    ));
                    Ok(Json::Null)
                }
                ValueType::Map(map) => {
                    closed(object, &["type", "entries"], path)?;
                    let entries = object["entries"]
                        .as_array()
                        .ok_or_else(|| wrong_kind_at(path, "entries"))?;
                    let reserved = conversion.array(entries.len())?;
                    path.push("entries");
                    kids.extend(
                        entries
                            .iter()
                            .enumerate()
                            .map(|(index, entry)| CanonicalNode::Entry(entry, map, index)),
                    );
                    plan = Some(CanonicalBuild::Map(reserved));
                    Ok(Json::Null)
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
                    Ok(single(
                        "variant",
                        pair([
                            ("type", Json::String(name.to_owned())),
                            ("case", clone_node_json(&object["member"])),
                        ]),
                    ))
                }
                ValueType::Composite(key) => {
                    plan = Some(self.canonical_composite(object, key, path, conversion, kids)?);
                    Ok(Json::Null)
                }
                ValueType::Quantity(_)
                | ValueType::BoundedQuantity(_)
                | ValueType::CarriedQuantity(_) => {
                    if quantity_decimal {
                        closed(object, &["type", "coefficient", "scale", "unit"], path)?;
                        integer_text(&object["coefficient"], path, "coefficient", self.exec)?;
                        integer_text(&object["scale"], path, "scale", self.exec)?;
                        let unit = string_member(object, "unit", path)?;
                        let unit = self.unit_name_spelled(unit, path)?;
                        return Ok(json!({"kind": "quantity", "unit": unit,
                        "magnitude": {"kind": "decimal", "coefficient": object["coefficient"], "scale": object["scale"]}}));
                    }
                    closed(object, &["type", "numerator", "denominator", "unit"], path)?;
                    let unit = string_member(object, "unit", path)?;
                    let unit = self.unit_name_spelled(unit, path)?;
                    Ok(pair([
                        ("kind", Json::String("quantity".into())),
                        ("unit", Json::String(unit)),
                        (
                            "magnitude",
                            pair([
                                ("kind", Json::String("rational".into())),
                                ("numerator", clone_node_json(&object["numerator"])),
                                ("denominator", clone_node_json(&object["denominator"])),
                            ]),
                        ),
                    ]))
                }
                ValueType::Reference(_) => self.canonical_reference(form, object, path),
                ValueType::ClockReference => Err(wrong_kind(path)),
                ValueType::Population(_) => Err(ReadStop::Fault("population-already-read")),
            }
        })()?;
        match plan {
            Some(build) => Ok(fsl_foundation::walk::Entered::Open(CanonicalFrame {
                base,
                build,
            })),
            None => {
                path.0.truncate(base);
                Ok(fsl_foundation::walk::Entered::Done(ConvertedJson(leaf)))
            }
        }
    }

    fn canonical_reference(
        &self,
        form: &Json,
        object: &Map<String, Json>,
        path: &mut Path,
    ) -> Result<Json, ReadStop> {
        closed(
            object,
            &["type", "universe", "object_type", "identity"],
            path,
        )?;
        let world = self.world.ok_or_else(no_snapshot)?;
        let restore = world
            .restore_reference
            .ok_or(ReadStop::Fault("canonical-call-has-reference-adapter"))?;
        let reference = restore(form).map_err(|mut error| {
            if let ReadStop::Refusal(ref mut refusal) = error {
                if let super::super::RunRefusal::Reference(ref mut reference) = **refusal {
                    let pointer = match reference.as_mut() {
                        crate::reference_codec::ReferenceCodecError::HelperUnavailable {
                            pointer,
                            ..
                        }
                        | crate::reference_codec::ReferenceCodecError::IdentityCopy {
                            pointer,
                            ..
                        }
                        | crate::reference_codec::ReferenceCodecError::Universe {
                            pointer, ..
                        }
                        | crate::reference_codec::ReferenceCodecError::Native { pointer, .. }
                        | crate::reference_codec::ReferenceCodecError::Transition {
                            pointer, ..
                        }
                        | crate::reference_codec::ReferenceCodecError::Refused {
                            pointer, ..
                        }
                        | crate::reference_codec::ReferenceCodecError::Key { pointer, .. } => {
                            pointer
                        }
                    };
                    *pointer = format!("{}{pointer}", path.pointer());
                }
            }
            error
        })?;
        Ok(reference_form(&reference))
    }

    #[implements("FR-650-AC-13", "FR-650-AC-20")]
    fn canonical_composite<'s>(
        &'s self,
        object: &'s Map<String, Json>,
        declared: &NodeKey,
        path: &mut Path,
        conversion: &mut Conversion<'_>,
        kids: &mut fsl_foundation::walk::Kids<'_, '_, CanonicalNode<'s>>,
    ) -> Result<CanonicalBuild<'s>, ReadStop> {
        let name = object.get("name").ok_or_else(|| {
            defect_below(Code::InvalidRuntimeInput, "missing-member", path, &["name"])
        })?;
        let Some(declaration) = self
            .types
            .composites()
            .find(|candidate| declaration_form(&candidate.key()).is_ok_and(|form| &form == name))
        else {
            return Err(wrong_kind_at(path, "name"));
        };
        let conforms = (declaration.key() == *declared
            && matches!(declaration.shape(), CompositeShape::Union(_)))
            || self
                .types
                .composite_conforms(&declaration.key(), declared, self.bounds(), self.storage())
                .map_err(|stop| self.read_stop(stop, path))?;
        if !conforms {
            return Err(wrong_kind_at(path, "name"));
        }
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
                conversion.reserve_slots::<(String, Json)>(entries.len())?;
                path.push("fields");
                kids.extend(entries.iter().zip(fields).enumerate().map(
                    |(index, (entry, field))| CanonicalNode::Field(entry, field, index),
                ));
                Ok(CanonicalBuild::Record(legacy_name, fields))
            }
            CompositeShape::Tuple(positions) => {
                closed(object, &["type", "name", "components"], path)?;
                let reserved = Self::canonical_positions(
                    &object["components"],
                    positions,
                    path,
                    conversion,
                    kids,
                )?;
                Ok(CanonicalBuild::Tuple(legacy_name, reserved))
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
                let reserved = Self::canonical_positions(
                    &object["components"],
                    member.positions(),
                    path,
                    conversion,
                    kids,
                )?;
                Ok(CanonicalBuild::Union(legacy_name, name, reserved))
            }
        }
    }

    #[implements("FR-650-AC-13", "FR-650-AC-20")]
    fn canonical_positions<'s>(
        form: &'s Json,
        positions: &'s [ValueType],
        path: &mut Path,
        conversion: &mut Conversion<'_>,
        kids: &mut fsl_foundation::walk::Kids<'_, '_, CanonicalNode<'s>>,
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
        let reserved = conversion.array(values.len())?;
        kids.extend(
            values
                .iter()
                .zip(positions)
                .enumerate()
                .map(|(index, (value, declared))| {
                    CanonicalNode::Value(value, declared, ReadEdge::Index(index))
                }),
        );
        Ok(reserved)
    }

    pub(crate) fn write_canonical(&self, value: &Value) -> Result<Json, WriteStop> {
        let native = if let Value::Population(population) = value {
            let world = self
                .world
                .ok_or(WriteStop::Fault("population-result-has-object-world"))?;
            let binding = world
                .objects
                .resolve_population(population.clone())
                .ok_or(WriteStop::Fault("population-result-has-binding"))?;
            let mut elements = binding
                .members()
                .keys()
                .map(|key| {
                    let routed = |stop| WriteStop::Refusal(self.refusal_of(stop));
                    let object =
                        ObjectId::construct(key.object.clone(), self.bounds(), self.storage())
                            .map_err(routed)?;
                    let value = Value::Reference(
                        ObjectReference::construct(
                            key.universe.clone(),
                            key.type_identity.clone(),
                            object,
                            self.bounds(),
                            self.storage(),
                        )
                        .map_err(routed)?,
                    );
                    self.canonical_writer
                        .ok_or(WriteStop::Fault("canonical-call-has-typed-writer"))?(
                        &value
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            elements.sort_by_key(order_key);
            json!({"type": "set", "elements": elements})
        } else {
            self.canonical_writer
                .ok_or(WriteStop::Fault("canonical-call-has-typed-writer"))?(value)?
        };
        Ok(native)
    }
}

impl Forms<'_> {
    /// Whether `text` is the canonical JSON it parsed to. Malformed JSON is
    /// an input defect; any other stop is the route's.
    fn canonical_json_result(
        &self,
        text: &str,
        parsed: Result<JsonObject, Stop>,
        path: &Path,
    ) -> Result<(), ReadStop> {
        match parsed {
            Ok(value) if value.canonical_text() == text => Ok(()),
            Ok(_) => Err(defect(Code::InvalidRuntimeInput, "invalid-value", path)),
            Err(stop) => Err(self.read_stop(stop, path)),
        }
    }

    /// The name of the unit the identity text `text` spells.
    fn unit_name_spelled(&self, text: &str, path: &Path) -> Result<String, ReadStop> {
        let limits = crate::id_text::WireLimits::new(self.bounds(), self.storage());
        let unit = match crate::id_text::unit_from_text(text, &limits)
            .map_err(|stop| self.read_stop(stop, path))?
        {
            Some(crate::id_text::UnitSpelling::Declared(node)) => UnitId::Declared(node),
            Some(crate::id_text::UnitSpelling::Compound(unit)) => unit,
            None => return Err(wrong_kind_at(path, "unit")),
        };
        self.unit_name(&unit)
            .map_err(|stop| self.read_stop(stop, path))?
            .ok_or_else(|| wrong_kind_at(path, "unit"))
    }
}

fn closed(object: &Map<String, Json>, members: &[&str], path: &Path) -> Result<(), ReadStop> {
    identity_form::closed_object(object, members, path)
}

fn native_form(object: &Map<String, Json>, kind: &str) -> Json {
    let mut payload = object.clone();
    payload.remove("type");
    payload.insert("kind".to_owned(), json!(kind));
    Json::Object(payload)
}

fn declaration_form(key: &NodeKey) -> Result<Json, ReadStop> {
    fsl_eval::simulation::model::run_declaration_name(key)
        .map(Json::String)
        .ok_or(ReadStop::Fault("run-type-has-declaration-name"))
}

/// Preserve the typed reader's refusal while locating it in the caller's
/// canonical tree, including record slots and native optional-field wrappers.
#[implements("FR-650-AC-25")]
#[ix_trace_rs::string_edge]
pub(super) fn canonical_pointer(mut canonical: &Json, mut native: &Json, pointer: &str) -> String {
    let mut path = Path::new();
    let mut segments = pointer
        .strip_prefix('/')
        .unwrap_or("")
        .split('/')
        .peekable();
    if pointer.is_empty() {
        return String::new();
    }
    while let Some(segment) = segments.next() {
        let segment = segment.replace("~1", "/").replace("~0", "~");
        let kind = canonical.get("type").and_then(Json::as_str);
        if matches!(
            segment.as_str(),
            "record" | "tuple" | "variant" | "reference"
        ) && native.get(&segment).is_some()
        {
            native = &native[&segment];
            continue;
        }
        if segment == "present" && kind != Some("option") && native.get("present").is_some() {
            native = &native["present"];
            continue;
        }
        if segment == "fields" && kind == Some("record") {
            path.push("fields");
            canonical = &canonical["fields"];
            native = &native["fields"];
            if let Some(name) = segments.next() {
                let name = name.replace("~1", "/").replace("~0", "~");
                let Some((index, field)) = canonical.as_array().and_then(|fields| {
                    fields
                        .iter()
                        .enumerate()
                        .find(|(_, field)| field["name"].as_str() == Some(&name))
                }) else {
                    path.push(&name);
                    continue;
                };
                path.push(&index.to_string());
                path.push("value");
                canonical = &field["value"];
                native = &native[&name];
            }
            continue;
        }
        let mapped = match segment.as_str() {
            "integer" | "boolean" | "present" => "value",
            "sequence" | "set" | "bag" | "ordered-set" => "elements",
            "map" => "entries",
            "case" => "member",
            "type" if kind == Some("reference") => "object_type",
            "type" if matches!(kind, Some("record" | "tuple" | "union" | "enum")) => "name",
            "object_identity" => "identity",
            "text" if canonical.get("value").is_some() => "value",
            other => other,
        };
        path.push(mapped);
        native = native
            .get(&segment)
            .or_else(|| {
                segment
                    .parse::<usize>()
                    .ok()
                    .and_then(|index| native.get(index))
            })
            .unwrap_or(&Json::Null);
        canonical = canonical
            .get(mapped)
            .or_else(|| {
                mapped
                    .parse::<usize>()
                    .ok()
                    .and_then(|index| canonical.get(index))
            })
            .unwrap_or(&Json::Null);
    }
    path.pointer()
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-650-AC-1", "FSpec-FR-181-AC-26")]
    fn canonical_json_storage_failure_is_not_an_input_defect() {
        let path = Path::new();
        let bounds = crate::route::test_bounds();
        let exec = crate::route::route_exec(&bounds);
        let types = TypeEnvironment::bounded(
            Vec::new(),
            Vec::new(),
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            &bounds,
            exec.storage().budget(),
        )
        .unwrap();
        let forms = Forms::new(&types, &[], &exec);
        assert!(forms
            .canonical_json_result(
                "[]",
                JsonObject::from_json_text("[]", &bounds, exec.storage().budget()),
                &path,
            )
            .is_ok());
        for text in ["{", "{\"a\": 1}"] {
            let Err(ReadStop::Defect(error)) = forms.canonical_json_result(
                text,
                JsonObject::from_json_text(text, &bounds, exec.storage().budget()),
                &path,
            ) else {
                panic!("malformed or noncanonical text must be an input defect");
            };
            assert_eq!(error.code, Code::InvalidRuntimeInput);
            assert_eq!(error.cause, "invalid-value");
            assert_eq!(error.path, "");
        }
        assert!(matches!(
            forms.canonical_json_result(
                "[]",
                Err(filament_exact::Stop::Physical(
                    filament_exact::PhysicalStop::Allocation { requested_bytes: 1 },
                )),
                &path
            ),
            Err(ReadStop::Refusal(refusal))
                if matches!(
                    refusal.as_ref(),
                    super::super::super::call::RunRefusal::KernelStop(
                        filament_exact::Stop::Physical(
                            filament_exact::PhysicalStop::Allocation { requested_bytes: 1 }
                        )
                    )
                )
        ));
    }
}
