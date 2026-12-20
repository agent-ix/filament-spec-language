// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-360 item 10: encoding a value that holds a variant value as an FR-106
//! value form. The reader of the `variant` form is in `tree`, its admission in
//! `document`; this is the writer, so a decode followed by an encode yields the
//! same typed observation.

use std::collections::BTreeMap;

use filament_exact::{
    Bounds, CollectionKind, EnumMember, FieldValue, NodeKey, SemanticStop, Stop, StorageBudget,
    Value, VariantId,
};
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};

use super::{
    collection_tag, fault, model_views, AdmissionFailure, ModelNormalizationLimits,
    ModelSelections, NativeKind, RawNativeKind, RawNode, SnapshotValue,
};

use crate::model::intake::ModelPackageInput;

/// Why [`ValueEncoder::walk`] wrote no form: the value holds a form the
/// encoder does not write, or the kernel stopped a number's spelling.
enum Unwritten {
    Unsupported,
    Stopped(Stop),
}

impl From<Stop> for Unwritten {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// A decimal's canonical coefficient and scale from its retained
/// coefficient spelling: trailing zeros removed while the scale is
/// positive, and zero as `(0, 0)`.
fn normalized_decimal(coefficient: &str, scale: u32) -> (&str, u32) {
    if coefficient == "0" {
        return ("0", 0);
    }
    let mut coefficient = coefficient;
    let mut scale = scale;
    while scale > 0 {
        match coefficient.strip_suffix('0') {
            Some(shorter) => {
                coefficient = shorter;
                scale -= 1;
            }
            None => break,
        }
    }
    (coefficient, scale)
}

/// Writes kernel values as snapshot value forms, naming each variant value by
/// the IR node identity of its variant type and its exact case name.
pub struct ValueEncoder<'t> {
    variants: BTreeMap<VariantId, (String, String)>,
    records: BTreeMap<NodeKey, String>,
    types: &'t TypeEnvironment,
}

impl<'t> ValueEncoder<'t> {
    /// The encoder over the variant types of `model_selections`, re-derived
    /// from `packages` as admission re-derives them, so a value it writes names
    /// the type and case admission reads back to the same value.
    ///
    /// # Errors
    ///
    /// The model re-admission and normalization refusals of
    /// [`super::admit_current_snapshot`].
    pub fn over<'a>(
        model_selections: impl Into<ModelSelections<'a>>,
        types: &'t TypeEnvironment,
        packages: &ModelPackageInput,
        limits: ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AdmissionFailure> {
        let views = model_views(model_selections, packages, limits, bounds, storage)?;
        let mut variants = BTreeMap::new();
        let mut records = BTreeMap::new();
        for view in &views {
            for record in &view.view.domain_package().records {
                if let crate::model::domain_package::DomainPackageRecord::RecordValueType(
                    declared,
                ) = record
                {
                    match crate::model::key::record_node_key(record, bounds, storage) {
                        Ok(Some(key)) => {
                            records.insert(key, declared.key.node.clone());
                        }
                        // A declaration without a valid structural key has no
                        // record value to encode.
                        Ok(None) | Err(Stop::Semantic(SemanticStop::NodeKey(_))) => {}
                        Err(stop) => return Err(stop.into()),
                    }
                }
            }
            let declared = crate::model::variant_declaration::variant_type_declarations(
                &view.view, "", bounds, storage,
            )
            .map_err(|_| fault("variant-type-declaration"))?;
            for (key, declaration) in declared {
                for case in declaration.cases() {
                    variants.insert(case.variant(), (key.node.clone(), case.name().to_owned()));
                }
            }
        }
        Ok(Self {
            variants,
            records,
            types,
        })
    }

    /// `value` as a value form, or `None` when it holds a form this encoder
    /// does not write: an enum member of no variant type, a record of no
    /// selected record value type, or a reference, which needs the
    /// population only a snapshot knows. The encoder writes exactly the forms
    /// admission reads back from a value: a Boolean, an integer, a Decimal,
    /// a Rational, a Float, a Text, a
    /// variant, a record, an `Option` and a `Sequence`, `Set`, `Bag` or
    /// `OrderedSet` of them.
    ///
    /// Every value inside the element of a `Set` or `Bag` is written in its
    /// canonical encoding (FR-106 "Set, bag and ordered-set values"): a Decimal
    /// by its normalized coefficient and scale, a Text
    /// by its retained sequence under its profile, the FR-141 compared form,
    /// so that equal elements write identically. A Text elsewhere keeps the
    /// payload it was admitted with. [`SnapshotValue::to_json`] then orders a
    /// set's or bag's elements by their encoded bytes.
    ///
    /// The walk keeps its own heap stack, so a value of any depth encodes in
    /// constant native stack. Numbers are spelled under the caller's bounds
    /// and storage.
    ///
    /// # Errors
    ///
    /// The kernel stop of a number's spelling.
    pub fn encode(
        &self,
        value: &Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<SnapshotValue>, Stop> {
        match self.walk(value, bounds, storage) {
            Ok(written) => Ok(Some(written)),
            Err(Unwritten::Unsupported) => Ok(None),
            Err(Unwritten::Stopped(stop)) => Err(stop),
        }
    }

    fn walk(
        &self,
        value: &Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SnapshotValue, Unwritten> {
        enum Work<'v> {
            /// Write the value; the flag is whether it sits inside the
            /// element of a set or bag.
            Read(&'v Value, bool),
            Present,
            Absent,
            Collection(CollectionKind, usize),
            Record(String, Vec<String>),
        }
        let mut work = vec![Work::Read(value, false)];
        let mut done: Vec<SnapshotValue> = Vec::new();
        while let Some(next) = work.pop() {
            bounds.poll()?;
            match next {
                Work::Present => {
                    let inner = done.pop().ok_or(Unwritten::Unsupported)?;
                    done.push(SnapshotValue::present(inner));
                }
                Work::Absent => done.push(SnapshotValue::absent()),
                Work::Record(type_identity, names) => {
                    let values = done.split_off(
                        done.len()
                            .checked_sub(names.len())
                            .ok_or(Unwritten::Unsupported)?,
                    );
                    done.push(SnapshotValue::record(
                        type_identity,
                        names.into_iter().zip(values).collect(),
                    ));
                }
                Work::Collection(kind, len) => {
                    let items =
                        done.split_off(done.len().checked_sub(len).ok_or(Unwritten::Unsupported)?);
                    done.push(SnapshotValue::collection(kind, items));
                }
                Work::Read(Value::Boolean(held), _) => done.push(SnapshotValue::boolean(*held)),
                Work::Read(Value::Integer(held), _) => {
                    done.push(SnapshotValue::integer(
                        held.to_decimal_text(bounds, storage)?.as_str(),
                    ));
                }
                Work::Read(Value::Decimal(held), canonical) => {
                    let representation = held.representation();
                    let spelled = representation
                        .coefficient()
                        .to_decimal_text(bounds, storage)?;
                    let (coefficient, scale) = if canonical {
                        normalized_decimal(spelled.as_str(), representation.scale())
                    } else {
                        (spelled.as_str(), representation.scale())
                    };
                    done.push(SnapshotValue::native(
                        RawNativeKind::Known(NativeKind::Decimal),
                        vec![
                            ("coefficient".to_owned(), Some(coefficient.to_owned())),
                            ("scale".to_owned(), Some(scale.to_string())),
                        ],
                    ));
                }
                Work::Read(Value::Float(held), _) => {
                    let (kind, bits) = match held.width() {
                        filament_exact::IeeeWidth::Binary32 => {
                            (NativeKind::Float32, format!("{:08x}", held.bits()))
                        }
                        filament_exact::IeeeWidth::Binary64 => {
                            (NativeKind::Float64, format!("{:016x}", held.bits()))
                        }
                    };
                    done.push(SnapshotValue::native(
                        RawNativeKind::Known(kind),
                        vec![("bits".to_owned(), Some(bits))],
                    ));
                }
                Work::Read(Value::Rational(held), _) => done.push(SnapshotValue::native(
                    RawNativeKind::Known(NativeKind::Rational),
                    vec![
                        (
                            "numerator".to_owned(),
                            Some(
                                held.numerator()
                                    .to_decimal_text(bounds, storage)?
                                    .as_str()
                                    .to_owned(),
                            ),
                        ),
                        (
                            "denominator".to_owned(),
                            Some(
                                held.denominator()
                                    .to_decimal_text(bounds, storage)?
                                    .as_str()
                                    .to_owned(),
                            ),
                        ),
                    ],
                )),
                Work::Read(Value::Text(held), canonical) => {
                    let written = if canonical {
                        held.retained()
                    } else {
                        held.payload().as_str()
                    };
                    done.push(SnapshotValue::native(
                        RawNativeKind::Known(NativeKind::Text),
                        vec![("text".to_owned(), Some(written.to_owned()))],
                    ));
                }
                Work::Read(Value::Enum(member), _) => {
                    done.push(self.variant(member).ok_or(Unwritten::Unsupported)?)
                }
                Work::Read(Value::Quantity(quantity), _) => done.push(SnapshotValue::quantity(
                    super::document::unit_name(self.types, quantity.unit().clone())
                        .ok_or(Unwritten::Unsupported)?,
                    quantity.magnitude(),
                    bounds,
                    storage,
                )?),
                Work::Read(Value::Option(option), canonical) => match option.payload() {
                    None => done.push(SnapshotValue::absent()),
                    Some(payload) => {
                        work.push(Work::Present);
                        work.push(Work::Read(payload, canonical));
                    }
                },
                Work::Read(Value::Collection(collection), canonical) => {
                    let kind = collection.collection_type().kind();
                    let canonical =
                        canonical || matches!(kind, CollectionKind::Set | CollectionKind::Bag);
                    let elements = collection.elements();
                    work.push(Work::Collection(kind, elements.len()));
                    // Pushed last-first, so the first element is written first.
                    work.extend(
                        elements
                            .iter()
                            .rev()
                            .map(|element| Work::Read(element, canonical)),
                    );
                }
                Work::Read(Value::Composite(composite), canonical) => {
                    let type_identity = self
                        .records
                        .get(composite.declaration())
                        .ok_or(Unwritten::Unsupported)?;
                    let CompositeShape::Record(declared) = self
                        .types
                        .composite(composite.declaration(), bounds, storage)?
                        .ok_or(Unwritten::Unsupported)?
                        .shape()
                    else {
                        return Err(Unwritten::Unsupported);
                    };
                    let names: Vec<String> = declared
                        .iter()
                        .map(|field| field.name().to_owned())
                        .collect();
                    work.push(Work::Record(type_identity.clone(), names));
                    // Pushed last-first, so the first field is written first.
                    for slot in composite.slots().iter().rev() {
                        work.push(match slot {
                            FieldValue::Present(held) => Work::Read(held, canonical),
                            FieldValue::Absent => Work::Absent,
                            FieldValue::Null => return Err(Unwritten::Unsupported),
                        });
                    }
                }
                Work::Read(_, _) => return Err(Unwritten::Unsupported),
            }
        }
        done.pop().ok_or(Unwritten::Unsupported)
    }

    fn variant(&self, member: &EnumMember) -> Option<SnapshotValue> {
        let (type_identity, case) = self.variants.get(member.variant())?;
        Some(SnapshotValue::variant(type_identity.clone(), case.clone()))
    }
}

impl SnapshotValue {
    /// This value as its wire JSON. A `variant` writes exactly its `type` and
    /// `case`. Nodes are held children first, so one pass over the arena builds
    /// every value from the values it holds, in constant native stack.
    ///
    /// # Errors
    ///
    /// A `Fault` when an element of a set or a bag has no RFC 8785 form, so
    /// no canonical order.
    pub fn to_json(&self) -> Result<serde_json::Value, AdmissionFailure> {
        use serde_json::{json, Map, Value as Json};
        let mut built: Vec<Option<Json>> = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let value = match node {
                RawNode::NonObject | RawNode::ObjectMembers(_) => {
                    return Err(fault("value-envelope-is-admitted"))
                }
                RawNode::Boolean(held) => json!({"boolean": held}),
                RawNode::Integer(spelling) => json!({"integer": spelling}),
                RawNode::Native(native) => {
                    // A `kind` that was not text, and a member that was not
                    // text, are held only to be refused by admission; they
                    // are written as `null`.
                    native_json(native)
                }
                RawNode::Absent => json!({"absent": {}}),
                RawNode::Present(inner) => json!({"present": take(&mut built, *inner)}),
                RawNode::Reference(reference) => json!({"reference": {
                    "population": reference.population, "key": reference.key,
                }}),
                RawNode::Collection { kind, items } => {
                    let mut items: Vec<Json> =
                        items.iter().map(|item| take(&mut built, *item)).collect();
                    // A set and a bag carry no element order: the wire orders
                    // them by encoded bytes, so one value has one document.
                    if matches!(kind, CollectionKind::Set | CollectionKind::Bag) {
                        let mut keyed = Vec::with_capacity(items.len());
                        for item in items {
                            keyed.push((canonical_bytes(&item)?, item));
                        }
                        keyed.sort_by(|left, right| left.0.cmp(&right.0));
                        items = keyed.into_iter().map(|(_, item)| item).collect();
                    }
                    let mut object = Map::new();
                    object.insert(collection_tag(*kind).to_owned(), Json::Array(items));
                    Json::Object(object)
                }
                RawNode::Tuple {
                    type_identity,
                    components,
                    ..
                } => {
                    let mut payload = Map::new();
                    if let Some(type_identity) = type_identity {
                        payload.insert("type".to_owned(), json!(type_identity));
                    }
                    if let Some(components) = components {
                        payload.insert(
                            "components".to_owned(),
                            json!(components
                                .iter()
                                .map(|index| take(&mut built, *index))
                                .collect::<Vec<_>>()),
                        );
                    }
                    json!({"tuple": payload})
                }
                RawNode::Record {
                    type_identity,
                    fields,
                    ..
                } => {
                    let mut members = Map::new();
                    for (name, index) in fields {
                        members.insert(name.clone(), take(&mut built, *index));
                    }
                    json!({"record": {"type": type_identity, "fields": members}})
                }
                RawNode::Variant {
                    type_identity,
                    case,
                    components,
                    ..
                } => {
                    let mut payload = Map::new();
                    if let Some(type_identity) = type_identity {
                        payload.insert("type".to_owned(), json!(type_identity));
                    }
                    if let Some(case) = case {
                        payload.insert("case".to_owned(), json!(case));
                    }
                    if let Some(components) = components {
                        payload.insert(
                            "components".to_owned(),
                            json!(components
                                .iter()
                                .map(|index| take(&mut built, *index))
                                .collect::<Vec<_>>()),
                        );
                    }
                    json!({"variant": payload})
                }
            };
            built.push(Some(value));
        }
        Ok(take(&mut built, self.root))
    }
}

/// The RFC 8785 bytes of `value`, the order a set's and a bag's elements are
/// written in.
fn canonical_bytes(value: &serde_json::Value) -> Result<Vec<u8>, AdmissionFailure> {
    let text = value.to_string().into_bytes();
    let read = filament_canonical::read(&text, u64::MAX)
        .map_err(|_| fault("collection-element-reads-back"))?;
    filament_canonical::to_vec(&read, filament_canonical::Limits::new(u64::MAX))
        .map_err(|_| fault("collection-element-has-a-canonical-form"))
}

/// The built value at `index`, left empty: every node is a child of at most
/// one parent.
fn take(built: &mut [Option<serde_json::Value>], index: usize) -> serde_json::Value {
    built
        .get_mut(index)
        .and_then(Option::take)
        .unwrap_or(serde_json::Value::Null)
}

/// A native payload object as its wire JSON, a member that is itself a
/// payload object (a Quantity's `magnitude`) written as that object. A
/// `kind` that was not text, and a member that was not text, are held only
/// to be refused by admission; they are written as `null`.
fn native_json(native: &super::NativeObject) -> serde_json::Value {
    use serde_json::{json, Map, Value as Json};
    let mut object = Map::new();
    object.insert(
        "kind".to_owned(),
        match native.kind {
            RawNativeKind::Known(NativeKind::String) => json!("string"),
            RawNativeKind::Known(NativeKind::Uuid) => json!("uuid"),
            RawNativeKind::Known(NativeKind::Timestamp) => json!("timestamp"),
            RawNativeKind::Known(NativeKind::Bytes) => json!("bytes"),
            RawNativeKind::Known(NativeKind::JsonObject) => json!("json_object"),
            RawNativeKind::Known(NativeKind::Text) => json!("text"),
            RawNativeKind::Known(NativeKind::Quantity) => json!("quantity"),
            RawNativeKind::Known(NativeKind::Rational) => json!("rational"),
            RawNativeKind::Known(NativeKind::Decimal) => json!("decimal"),
            RawNativeKind::Known(NativeKind::Float32) => json!("float32"),
            RawNativeKind::Known(NativeKind::Float64) => json!("float64"),
            RawNativeKind::Unknown | RawNativeKind::NotText => Json::Null,
        },
    );
    for (name, text) in &native.members {
        object.insert(name.clone(), json!(text));
    }
    for (name, nested) in &native.objects {
        object.insert(name.clone(), native_json(nested));
    }
    Json::Object(object)
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::*;
    use filament_exact::{CollectionType, Decimal, DecimalType, Integer, RoundingMode, ValueType};
    use fsl_semantics_value::test_context::context;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[trace("TC-1171", "FR-106-AC-53", "FR-106-AC-55", "FR-106-AC-57")]
    #[test]
    fn native_collection_encoder_keeps_scalar_spelling_and_canonicalizes_nested_elements() {
        let (bounds, storage) = context();
        let types = TypeEnvironment::default();
        let encoder = ValueEncoder {
            variants: BTreeMap::new(),
            records: BTreeMap::new(),
            types: &types,
        };
        let encode = |value: &Value| {
            encoder
                .encode(value, &bounds, &storage)
                .expect("the spelling completes")
                .expect("the encoder writes the value")
                .to_json()
                .expect("the form has a canonical order")
        };
        let decimal = || {
            Value::Decimal(
                Decimal::from_coefficient(Integer::from(150_i64), 2, &bounds, &storage)
                    .expect("a test decimal"),
            )
        };
        assert_eq!(
            encode(&decimal()),
            json!({"kind":"decimal","coefficient":"150","scale":"2"})
        );
        let slot = ValueType::Decimal(
            DecimalType::from_bounds(
                Integer::from(0_i64),
                Integer::from(10000_i64),
                2,
                2,
                RoundingMode::Exact,
                &bounds,
                &storage,
            )
            .expect("the bounds are admitted")
            .expect("a test decimal type"),
        );
        let sequence = CollectionType::new(CollectionKind::Sequence, slot, None);
        let inner = crate::model::observation::completed(filament_exact::form_collection(
            &sequence,
            vec![decimal()],
            &bounds,
            &storage,
        ))
        .expect("a test sequence");
        let element = ValueType::collection(sequence, &bounds, &storage).expect("a test type");
        let bag = CollectionType::new(CollectionKind::Bag, element, None);
        let value = crate::model::observation::completed(filament_exact::form_collection(
            &bag,
            vec![inner],
            &bounds,
            &storage,
        ))
        .expect("a test bag");
        assert_eq!(
            encode(&value),
            json!({"bag":[{"sequence":[{"kind":"decimal","coefficient":"15","scale":"1"}]}]})
        );
        for (value, expected) in [
            (
                Value::Float(filament_exact::IeeeValue::binary32(0x8000_0000)),
                json!({"kind":"float32","bits":"80000000"}),
            ),
            (
                Value::Float(filament_exact::IeeeValue::binary64(0x7ff8_0000_0000_0001)),
                json!({"kind":"float64","bits":"7ff8000000000001"}),
            ),
            (
                Value::Rational(
                    filament_exact::Rational::from_parts(
                        &Integer::from(2_i64),
                        &Integer::from(4_i64),
                        &bounds,
                        &storage,
                    )
                    .expect("a test rational"),
                ),
                json!({"kind":"rational","numerator":"1","denominator":"2"}),
            ),
        ] {
            assert_eq!(encode(&value), expected);
        }
    }

    #[trace("FR-106-AC-57")]
    #[test]
    fn a_decimal_normalizes_by_its_trailing_zeros_and_zero_has_scale_zero() {
        assert_eq!(normalized_decimal("150", 2), ("15", 1));
        assert_eq!(normalized_decimal("-1200", 2), ("-12", 0));
        assert_eq!(normalized_decimal("1000", 5), ("1", 2));
        assert_eq!(normalized_decimal("7", 3), ("7", 3));
        assert_eq!(normalized_decimal("0", 4), ("0", 0));
    }
}
