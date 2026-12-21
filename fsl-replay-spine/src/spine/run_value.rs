// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-650: the run value form. One reader turns a JSON argument into the
//! `filament_exact::Value` of its parameter's declared type, and one writer
//! turns a completed value into the same form, so a completed result can be
//! passed back as an argument.
//!
//! The forms are FR-106's closed value grammar with FR-650's tuple and union
//! payload forms. A type is named by the declared name of a declaration of the
//! unit's own source.

use std::collections::BTreeSet;

use super::identity_form;
use filament_checked::model::scope::CheckedEnumBinding;
use filament_exact::{
    CollectionKind, CollectionType, Decimal, EffectiveId, EnumMember, FieldValue, IeeeValue,
    IeeeWidth, Integer, JsonObject, MapType, NodeKey, Outcome, Stop, ObjectId, ObjectReference,
    OptionValue, Presence, Quantity, Rational, TextPayload, UnitId, UniverseId, Value, ValueType,
};
use filament_semantic_value::admission::PathStep;
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use fsl_foundation::diagnostic::Code;
use fsl_foundation::exec::Exec;
use fsl_package_base::SourceEnumCatalogError;
use fsl_package_read::source_enum_catalog::{EnumScope, SourceEnumCatalog};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::state::CompositeBounds;
use ix_trace_rs::implements;
use serde_json::{json, Map, Value as Json};

#[cfg(test)]
mod accounting_tests;
#[cfg(test)]
mod fixture;
#[cfg(test)]
mod admitted_enum_forms_tests;
mod canonical;
#[cfg(test)]
mod read_depth_tests;
#[cfg(test)]
mod read_oracle;
#[cfg(test)]
mod read_stack_tests;
pub mod references;
pub use crate::reference_codec::refusal::{
    catalog_error_cause, catalog_error_code, reference_cancel_cause, reference_error_cause,
    reference_error_code, reference_error_pointer,
};
pub(crate) use crate::NormalizationReferenceBudget;
pub(crate) use references::{
    catalog_refusal, reference_helper_details, reference_refusal, write_run_value,
};

/// The unit bound an argument's quantity violates (FSpec FR-154 "Unit
/// bounds").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnitBoundDefect {
    /// The constraint's identity.
    pub constraint: String,
    /// `max` or `min`.
    pub keyword: &'static str,
    /// The bound, spelled canonically.
    pub bound: String,
}

/// One argument defect: the catalog code and cause FR-650's table names, and
/// the JSON pointer of the defect inside the argument's `value`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArgumentDefect {
    /// The refusal's catalog code.
    pub code: Code,
    /// The refusal's cause.
    pub cause: &'static str,
    /// The JSON pointer inside the argument's `value`; empty for the value
    /// itself.
    pub path: String,
    /// The unit bound violated, when the defect is one.
    pub unit_bound: Option<Box<UnitBoundDefect>>,
}

/// A canonical typed value read stopped before it produced its native form.
#[derive(Debug)]
pub enum CanonicalValueReadError {
    /// The input is outside the declared type's canonical form.
    Defect(ArgumentDefect),
    /// An established reader invariant is broken.
    Fault(&'static str),
    /// An owning runtime refusal stopped admission.
    Refusal(Box<super::RunRefusal>),
}

/// Admit one FR-181 typed canonical value and return its normalized FR-106
/// form for consumers of the shared observation-value reader.
#[implements("FR-650-AC-25")]
pub fn admit_canonical_value_form(
    form: &Json,
    declared: &ValueType,
    types: &TypeEnvironment,
    enums: &[CheckedEnumBinding],
    exec: &Exec,
) -> Result<Json, CanonicalValueReadError> {
    let forms = Forms::new(types, enums, exec);
    forms
        .read_canonical_with_form(form, declared)
        .map(|(_, normalized)| normalized)
        .map_err(|stop| match stop {
            ReadStop::Defect(defect) => CanonicalValueReadError::Defect(defect),
            ReadStop::Fault(invariant) => CanonicalValueReadError::Fault(invariant),
            ReadStop::Refusal(refusal) => CanonicalValueReadError::Refusal(refusal),
        })
}

/// Why a read stopped.
#[derive(Debug)]
#[doc(hidden)]
pub enum ReadStop {
    /// The argument is not a value of the parameter's declared type.
    Defect(ArgumentDefect),
    /// An established invariant of the checked package is broken.
    Fault(&'static str),
    /// An owning admission or resource refusal from reference conversion.
    Refusal(Box<super::RunRefusal>),
}

/// Why a write stopped.
#[derive(Debug)]
pub(crate) enum WriteStop {
    /// The value has no run value form, or nests deeper than the form's
    /// bound.
    NoForm,
    /// An established invariant of the checked package is broken.
    Fault(&'static str),
    /// An owning reference conversion refusal.
    Refusal(Box<super::RunRefusal>),
}

type CanonicalValueWriter<'a> = dyn Fn(&Value) -> Result<Json, WriteStop> + 'a;
type ReferenceRestorer<'a> = dyn Fn(&Json) -> Result<ObjectReference, ReadStop> + 'a;

/// Whether a checked enum binding admits exactly the kernel `ValueType::Enum`
/// `shape` (ADR-013 O-14): its members are already in FR-141 canonical order.
fn binding_has_shape(
    binding: &CheckedEnumBinding,
    shape: &filament_exact::EnumShape,
    bounds: &filament_exact::Bounds,
) -> Result<bool, filament_exact::Stop> {
    if binding.ordered() != shape.is_ordered() {
        return Ok(false);
    }
    let mut members = binding.members().iter();
    let mut variants = shape.variants();
    loop {
        bounds.poll()?;
        match (members.next(), variants.next()) {
            (None, None) => return Ok(true),
            (Some(member), Some(variant)) if member.variant() == *variant => {}
            _ => return Ok(false),
        }
    }
}

/// The declarations of one checked package a value form names.
#[derive(Clone, Copy)]
#[doc(hidden)]
pub struct Forms<'a> {
    types: &'a TypeEnvironment,
    enums: EnumBacking<'a>,
    /// The package string the unit's own declarations live in.
    own_package: &'a str,
    /// The call's object world, when the call names a snapshot.
    world: Option<&'a World<'a>>,
    canonical_writer: Option<&'a CanonicalValueWriter<'a>>,
    /// The route's context: every value the forms build is admitted under its
    /// bounds and storage, and its cancellation is polled.
    exec: &'a Exec<'a>,
}

#[derive(Clone, Copy)]
enum EnumBacking<'a> {
    Checked(&'a [CheckedEnumBinding]),
    Admitted {
        catalog: &'a SourceEnumCatalog,
        /// Whether the caller granted native enum lookups; each lookup is a
        /// native phase over the route's bounds and storage.
        permitted: bool,
    },
}

#[derive(Clone, Copy)]
enum EnumQuery<'a> {
    Shape(&'a filament_exact::EnumShape),
    Variant(&'a filament_exact::VariantId),
}

/// The object world of a call (FR-650 "Arguments"): the admitted snapshot's
/// objects and the universe each Reference type's objects live in.
#[doc(hidden)]
pub struct World<'a> {
    /// The admitted objects and populations.
    pub objects: &'a ObjectEnvironment,
    /// The universe of the objects of a declared object type.
    pub universe_of: &'a dyn Fn(&EffectiveId) -> Option<UniverseId>,
    pub restore_reference: Option<&'a ReferenceRestorer<'a>>,
}

/// Edges carry only the next pointer segment; the fold owns the open path.
enum ReadEdge<'a> {
    Root,
    Name(&'a str),
    Index(usize),
}

impl ReadEdge<'_> {
    fn push(self, path: &mut Path) {
        match self {
            Self::Root => {}
            Self::Name(name) => path.push(name),
            Self::Index(index) => path.push(&index.to_string()),
        }
    }
}

enum ReadNode<'a> {
    Value(&'a Json, &'a ValueType, ReadEdge<'a>),
    Entry(&'a Json, &'a MapType, usize),
    Field(
        &'a Json,
        &'a filament_semantic_value::declaration::FieldDeclaration,
    ),
}

enum ReadOut {
    Value(Value),
    Entry(Value, Value),
    Field(FieldValue),
}

impl ReadOut {
    fn take(&mut self) -> Self {
        std::mem::replace(self, Self::Value(Value::Boolean(false)))
    }

    fn value(&mut self) -> Value {
        match self.take() {
            Self::Value(value) => value,
            _ => unreachable!("a typed value child returns a value"),
        }
    }
}

enum ReadBuild<'a> {
    Option(&'a ValueType),
    Collection(&'a CollectionType, &'static str),
    Map(&'a MapType),
    Entry,
    Field,
    Record(
        NodeKey,
        &'a [filament_semantic_value::declaration::FieldDeclaration],
    ),
    Tuple(NodeKey),
    Union(NodeKey, filament_exact::VariantId),
}

struct ReadFrame<'a> {
    base: usize,
    build: ReadBuild<'a>,
}

struct ReadValues<'a, 'f, 'p> {
    forms: &'a Forms<'f>,
    path: &'p mut Path,
}

impl<'a> fsl_foundation::walk::Fold for ReadValues<'a, '_, '_> {
    type Node = ReadNode<'a>;
    type Frame = ReadFrame<'a>;
    type Out = ReadOut;
    type Err = ReadStop;

    #[implements("FR-650-AC-11", "FR-650-AC-13")]
    fn enter(
        &mut self,
        node: Self::Node,
        kids: &mut fsl_foundation::walk::Kids<'_, '_, Self::Node>,
    ) -> Result<fsl_foundation::walk::Entered<Self::Frame, Self::Out>, ReadStop> {
        use fsl_foundation::walk::Entered;
        let base = self.path.0.len();
        let build = match node {
            ReadNode::Entry(form, map, index) => {
                self.path.push(&index.to_string());
                let entry = form.as_object().ok_or_else(|| wrong_kind(self.path))?;
                if let Some(extra) = entry
                    .keys()
                    .find(|name| !["key", "value"].contains(&name.as_str()))
                {
                    return Err(defect_below(
                        Code::InvalidRuntimeInput,
                        "unknown-member",
                        self.path,
                        &[extra],
                    ));
                }
                if !entry.contains_key("key") || !entry.contains_key("value") {
                    return Err(defect(
                        Code::InvalidRuntimeInput,
                        "missing-member",
                        self.path,
                    ));
                }
                kids.push(ReadNode::Value(
                    &entry["key"],
                    map.key(),
                    ReadEdge::Name("key"),
                ));
                kids.push(ReadNode::Value(
                    &entry["value"],
                    map.values(),
                    ReadEdge::Name("value"),
                ));
                ReadBuild::Entry
            }
            ReadNode::Field(form, field) => {
                self.path.push(field.name());
                let (form, edge) = if field.presence() == Presence::Optional {
                    let object = form.as_object().ok_or_else(|| wrong_kind(self.path))?;
                    if object.contains_key("absent") {
                        expect_empty_object(
                            tagged(object, "absent", self.path)?,
                            self.path,
                            "absent",
                        )?;
                        self.path.0.truncate(base);
                        return Ok(Entered::Done(ReadOut::Field(FieldValue::Absent)));
                    }
                    (
                        tagged(object, "present", self.path)?,
                        ReadEdge::Name("present"),
                    )
                } else {
                    (form, ReadEdge::Root)
                };
                kids.push(ReadNode::Value(form, field.value_type(), edge));
                ReadBuild::Field
            }
            ReadNode::Value(form, ty, edge) => {
                edge.push(self.path);
                let object = form.as_object().ok_or_else(|| wrong_kind(self.path))?;
                match ty {
                    ValueType::Option(payload) => {
                        if object.contains_key("absent") {
                            expect_empty_object(
                                tagged(object, "absent", self.path)?,
                                self.path,
                                "absent",
                            )?;
                            let payload_type = payload
                                .payload()
                                .checked_copy(self.forms.bounds(), self.forms.storage())
                                .map_err(|stop| self.forms.read_stop(stop, self.path))?;
                            let value = match OptionValue::construct_admitted(
                                payload_type,
                                None,
                                self.forms.bounds(),
                                self.forms.storage(),
                            ) {
                                Outcome::Completed(value) => value,
                                Outcome::Stopped(stop) => {
                                    return Err(self.forms.read_stop(stop, self.path))
                                }
                            };
                            self.path.0.truncate(base);
                            return Ok(Entered::Done(ReadOut::Value(value)));
                        }
                        let present = tagged(object, "present", self.path)?;
                        kids.push(ReadNode::Value(
                            present,
                            payload.payload(),
                            ReadEdge::Name("present"),
                        ));
                        ReadBuild::Option(payload.payload())
                    }
                    ValueType::Collection(collection) => {
                        let tag = tag_of(object).ok_or_else(|| wrong_kind(self.path))?;
                        if collection_kind(tag) != Some(collection.kind()) {
                            return Err(wrong_kind(self.path));
                        }
                        let tag = collection_tag(collection.kind());
                        let items = tagged(object, tag, self.path)?
                            .as_array()
                            .ok_or_else(|| wrong_kind_at(self.path, tag))?;
                        if let Some(violation) = collection.bound().and_then(|bound| {
                            bound.violation(filament_exact::length_amount(items.len()))
                        }) {
                            return Err(defect(
                                Code::CardinalityOutOfBound,
                                violation.as_str(),
                                self.path,
                            ));
                        }
                        self.path.push(tag);
                        kids.extend(items.iter().enumerate().map(|(index, item)| {
                            ReadNode::Value(item, collection.element(), ReadEdge::Index(index))
                        }));
                        ReadBuild::Collection(collection, tag)
                    }
                    ValueType::Map(map) => {
                        let items = tagged(object, "map", self.path)?
                            .as_array()
                            .ok_or_else(|| wrong_kind_at(self.path, "map"))?;
                        if let Some(violation) = map.bound().and_then(|bound| {
                            bound.violation(filament_exact::length_amount(items.len()))
                        }) {
                            return Err(defect(
                                Code::CardinalityOutOfBound,
                                violation.as_str(),
                                self.path,
                            ));
                        }
                        self.path.push("map");
                        kids.extend(
                            items
                                .iter()
                                .enumerate()
                                .map(|(index, item)| ReadNode::Entry(item, map, index)),
                        );
                        ReadBuild::Map(map)
                    }
                    ValueType::Composite(declared) => {
                        let tag = tag_of(object).ok_or_else(|| wrong_kind(self.path))?;
                        let declaration = self
                            .forms
                            .types
                            .composite(declared, self.forms.bounds(), self.forms.storage())
                            .map_err(|stop| self.forms.read_stop(stop, self.path))?
                            .ok_or(ReadStop::Fault("composite-declaration"))?;
                        let wanted = match declaration.shape() {
                            CompositeShape::Record(_) => "record",
                            CompositeShape::Tuple(_) => "tuple",
                            CompositeShape::Union(_) => "variant",
                        };
                        let payload =
                            tagged(object, tag, self.path).map_err(|_| wrong_kind(self.path))?;
                        if tag != wanted {
                            return Err(wrong_kind(self.path));
                        }
                        let payload = payload
                            .as_object()
                            .ok_or_else(|| wrong_kind_at(self.path, tag))?;
                        let own = self
                            .forms
                            .named_declaration(payload, declared, self.path, wanted)?;
                        let shape = self
                            .forms
                            .types
                            .composite(&own, self.forms.bounds(), self.forms.storage())
                            .map_err(|stop| self.forms.read_stop(stop, self.path))?
                            .ok_or(ReadStop::Fault("composite-declaration"))?
                            .shape();
                        match shape {
                            CompositeShape::Record(fields) => {
                                let form = payload
                                    .get("fields")
                                    .ok_or_else(|| missing_member_at(self.path, "record"))?;
                                if payload.len() != 2 {
                                    return Err(unknown_member_at(
                                        self.path,
                                        "record",
                                        payload,
                                        &["type", "fields"],
                                    ));
                                }
                                let members = form
                                    .as_object()
                                    .ok_or_else(|| wrong_kind_at2(self.path, "record", "fields"))?;
                                self.path.push("record");
                                self.path.push("fields");
                                if fields
                                    .iter()
                                    .any(|field| !members.contains_key(field.name()))
                                {
                                    return Err(defect(
                                        Code::InvalidRuntimeInput,
                                        "missing-member",
                                        self.path,
                                    ));
                                }
                                if let Some(extra) = members.keys().find(|name| {
                                    !fields.iter().any(|field| field.name() == name.as_str())
                                }) {
                                    return Err(defect_below(
                                        Code::InvalidRuntimeInput,
                                        "unknown-member",
                                        self.path,
                                        &[extra],
                                    ));
                                }
                                kids.extend(
                                    fields.iter().map(|field| {
                                        ReadNode::Field(&members[field.name()], field)
                                    }),
                                );
                                ReadBuild::Record(own, fields)
                            }
                            CompositeShape::Tuple(positions) => {
                                let form = payload
                                    .get("components")
                                    .ok_or_else(|| missing_member_at(self.path, "tuple"))?;
                                if payload.len() != 2 {
                                    return Err(unknown_member_at(
                                        self.path,
                                        "tuple",
                                        payload,
                                        &["type", "components"],
                                    ));
                                }
                                let items = form.as_array().ok_or_else(|| {
                                    wrong_kind_at2(self.path, "tuple", "components")
                                })?;
                                self.path.push("tuple");
                                self.path.push("components");
                                if items.len() != positions.len() {
                                    return Err(defect(
                                        Code::InvalidRuntimeInput,
                                        "invalid-value",
                                        self.path,
                                    ));
                                }
                                kids.extend(items.iter().zip(positions).enumerate().map(
                                    |(index, (item, ty))| {
                                        ReadNode::Value(item, ty, ReadEdge::Index(index))
                                    },
                                ));
                                ReadBuild::Tuple(own)
                            }
                            CompositeShape::Union(_) => {
                                let case = string_member_of(payload, "case", self.path, "variant")?;
                                let (_, member) = self
                                    .forms
                                    .types
                                    .union_member_named(
                                        &own,
                                        case,
                                        self.forms.bounds(),
                                        self.forms.storage(),
                                    )
                                    .map_err(|stop| self.forms.read_stop(stop, self.path))?
                                    .ok_or_else(|| invalid_at2(self.path, "variant", "case"))?;
                                let positions = member.positions();
                                let variant = member
                                    .member()
                                    .ok_or(ReadStop::Fault("union-member-is-sealed"))?
                                    .variant()
                                    .clone();
                                if let Some(extra) = payload.keys().find(|name| {
                                    !["type", "case", "components"].contains(&name.as_str())
                                }) {
                                    return Err(defect_below(
                                        Code::InvalidRuntimeInput,
                                        "unknown-member",
                                        self.path,
                                        &["variant", extra],
                                    ));
                                }
                                let items: &[Json] =
                                    match (payload.get("components"), positions.is_empty()) {
                                        (None, true) => &[],
                                        (None, false) => {
                                            return Err(missing_member_at(self.path, "variant"))
                                        }
                                        (Some(_), true) => {
                                            return Err(defect_below(
                                                Code::InvalidRuntimeInput,
                                                "unknown-member",
                                                self.path,
                                                &["variant", "components"],
                                            ))
                                        }
                                        (Some(form), false) => {
                                            form.as_array().map(Vec::as_slice).ok_or_else(|| {
                                                wrong_kind_at2(self.path, "variant", "components")
                                            })?
                                        }
                                    };
                                self.path.push("variant");
                                self.path.push("components");
                                if items.len() != positions.len() {
                                    return Err(defect(
                                        Code::InvalidRuntimeInput,
                                        "invalid-value",
                                        self.path,
                                    ));
                                }
                                kids.extend(items.iter().zip(positions).enumerate().map(
                                    |(index, (item, ty))| {
                                        ReadNode::Value(item, ty, ReadEdge::Index(index))
                                    },
                                ));
                                ReadBuild::Union(own, variant)
                            }
                        }
                    }
                    _ => {
                        let value = self.forms.read_leaf(form, ty, self.path)?;
                        self.path.0.truncate(base);
                        return Ok(Entered::Done(ReadOut::Value(value)));
                    }
                }
            }
        };
        Ok(Entered::Open(ReadFrame { base, build }))
    }

    #[implements("FR-650-AC-11", "FR-650-AC-13")]
    fn exit(&mut self, frame: Self::Frame, kids: &mut [ReadOut]) -> Result<ReadOut, ReadStop> {
        let value = match frame.build {
            ReadBuild::Entry => {
                return {
                    let key = kids[0].value();
                    let value = kids[1].value();
                    self.path.0.truncate(frame.base);
                    Ok(ReadOut::Entry(key, value))
                }
            }
            ReadBuild::Field => {
                return {
                    let value = kids[0].value();
                    self.path.0.truncate(frame.base);
                    Ok(ReadOut::Field(FieldValue::Present(value)))
                }
            }
            ReadBuild::Option(payload) => {
                let (bounds, storage) = (self.forms.bounds(), self.forms.storage());
                let payload_type = payload
                    .checked_copy(bounds, storage)
                    .map_err(|stop| self.forms.read_stop(stop, self.path))?;
                match OptionValue::construct_admitted(
                    payload_type,
                    Some(kids[0].value()),
                    bounds,
                    storage,
                ) {
                    Outcome::Completed(value) => value,
                    Outcome::Stopped(stop) => return Err(self.forms.read_stop(stop, self.path)),
                }
            }
            ReadBuild::Collection(collection, tag) => {
                let values: Vec<_> = kids.iter_mut().map(ReadOut::value).collect();
                // Collection membership errors name the parent, unlike map errors.
                self.path.pop();
                if collection.kind().is_unique() {
                    let duplicate =
                        first_duplicate(&values, self.forms.bounds(), self.forms.storage())
                            .map_err(|stop| self.forms.read_stop(stop, self.path))?;
                    if let Some(later) = duplicate {
                        return Err(defect_below(
                            Code::InvalidRuntimeInput,
                            "duplicate-member",
                            self.path,
                            &[tag, &later.to_string()],
                        ));
                    }
                }
                match collection.kind() {
                    CollectionKind::Sequence | CollectionKind::OrderedSet => {
                        match filament_exact::form_collection(
                            collection,
                            values,
                            self.forms.exec.bounds(),
                            self.forms.exec.storage().budget(),
                        ) {
                            Outcome::Completed(value) => value,
                            Outcome::Stopped(stop) => {
                                return Err(self.forms.read_stop(stop, self.path))
                            }
                        }
                    }
                    CollectionKind::Set | CollectionKind::Bag => {
                        match filament_exact::form_grouped(
                            collection,
                            values,
                            self.forms.exec.bounds(),
                            self.forms.exec.storage().budget(),
                        ) {
                            Outcome::Completed(value) => value,
                            Outcome::Stopped(stop) => {
                                return Err(self.forms.read_stop(stop, self.path))
                            }
                        }
                    }
                }
            }
            ReadBuild::Map(map) => {
                let entries = kids
                    .iter_mut()
                    .map(|child| match child.take() {
                        ReadOut::Entry(key, value) => (key, value),
                        _ => unreachable!("map entry"),
                    })
                    .collect();
                let map_type = map
                    .checked_copy(self.forms.bounds(), self.forms.storage())
                    .map_err(|stop| self.forms.read_stop(stop, self.path))?;
                filament_exact::from_admitted_map(
                    map_type,
                    entries,
                    self.forms.exec.bounds(),
                    self.forms.exec.storage().budget(),
                )
                .map_err(|stop| match stop {
                    Stop::Semantic(filament_exact::SemanticStop::Construction(refusal)) => {
                        match (refusal.component, refusal.cause) {
                            (
                                filament_exact::Component::Element(index),
                                filament_exact::ConstructionCause::DuplicateMember,
                            ) => defect_below(
                                Code::InvalidRuntimeInput,
                                "duplicate-member",
                                self.path,
                                &[&index.to_string(), "key"],
                            ),
                            _ => defect(Code::InvalidRuntimeInput, "invalid-value", self.path),
                        }
                    }
                    other => self.forms.read_stop(other, self.path),
                })?
            }
            ReadBuild::Record(own, fields) => {
                let slots = fields
                    .iter()
                    .zip(kids)
                    .map(|(field, child)| match child.take() {
                        ReadOut::Field(slot) => (field.name(), slot),
                        _ => unreachable!("record field"),
                    })
                    .collect::<Vec<_>>();
                self.forms
                    .types
                    .record(own, slots, self.forms.bounds(), self.forms.storage())
                    .map_err(|error| self.forms.construction_stop(error, self.path))?
            }
            ReadBuild::Tuple(own) => self
                .forms
                .types
                .tuple(
                    own,
                    kids.iter_mut().map(ReadOut::value).collect(),
                    self.forms.bounds(),
                    self.forms.storage(),
                )
                .map_err(|error| self.forms.construction_stop(error, self.path))?,
            ReadBuild::Union(own, variant) => self
                .forms
                .types
                .union(
                    own,
                    variant,
                    kids.iter_mut().map(ReadOut::value).collect(),
                    self.forms.bounds(),
                    self.forms.storage(),
                )
                .map_err(|error| self.forms.construction_stop(error, self.path))?,
        };
        self.path.0.truncate(frame.base);
        Ok(ReadOut::Value(value))
    }
}

impl<'a> Forms<'a> {
    /// Canonical boundary membership borrows the invocation's supplied run.
    /// Population membership remains the owned FSL binding check because the
    /// kernel intentionally has no generic Population admission.
    pub(crate) fn admit_supplied(
        &self,
        run: &mut filament_semantic_value::supplied_stop::SuppliedRun,
        position: usize,
        declared: &ValueType,
        value: &Value,
    ) -> Result<(), filament_semantic_value::supplied_stop::SuppliedFailure> {
        if matches!(declared, ValueType::Population(_)) {
            return Ok(());
        }
        run.admit(
            filament_semantic_value::supplied_stop::SuppliedPhase::Admission,
            position,
            self.types,
            declared,
            value,
        )
    }
    #[doc(hidden)]
    pub fn new(
        types: &'a TypeEnvironment,
        enums: &'a [CheckedEnumBinding],
        exec: &'a Exec<'a>,
    ) -> Self {
        Self {
            types,
            enums: EnumBacking::Checked(enums),
            own_package: "",
            world: None,
            canonical_writer: None,
            exec,
        }
    }

    /// A kernel stop met while reading the value at `path`: a semantic refusal
    /// is the argument's own defect; a cancellation, deadline, bound or
    /// storage stop stops the read and is never a defect of the argument.
    pub(crate) fn read_stop(&self, stop: Stop, path: &Path) -> ReadStop {
        read_stop(self.exec, stop, path)
    }

    /// The route's value bounds.
    fn bounds(&self) -> &'a filament_exact::Bounds {
        self.exec.bounds()
    }

    /// The route's live storage owner.
    fn storage(&self) -> &'a filament_exact::StorageBudget {
        self.exec.storage().budget()
    }

    /// A composite construction refusal is an argument defect; its stop is
    /// the route's stop.
    fn construction_stop(
        &self,
        error: filament_semantic_value::declaration::ConstructionError,
        path: &Path,
    ) -> ReadStop {
        match error {
            filament_semantic_value::declaration::ConstructionError::Refused(_) => {
                defect(Code::InvalidRuntimeInput, "invalid-value", path)
            }
            filament_semantic_value::declaration::ConstructionError::Stopped(stop) => {
                self.read_stop(stop, path)
            }
        }
    }

    /// Kernel membership of `value` in `value_type`; an environment failure
    /// is a non-member, a stop is the route's stop.
    fn admits(&self, value_type: &ValueType, value: &Value, path: &Path) -> Result<bool, ReadStop> {
        match self.types.admits(value_type, value, self.bounds(), self.storage()) {
            Ok(admitted) => Ok(admitted),
            Err(filament_semantic_value::declaration::EnvironmentError::Failure(_)) => Ok(false),
            Err(filament_semantic_value::declaration::EnvironmentError::Stopped(stop)) => {
                Err(self.read_stop(stop, path))
            }
        }
    }

    /// The decimal spelling of `integer`, under the route's bounds and storage.
    fn integer_text(&self, integer: &Integer) -> Result<String, WriteStop> {
        integer
            .to_decimal_text(self.bounds(), self.storage())
            .map(|text| text.as_str().to_owned())
            .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))
    }

    /// A source enum catalog failure as its run refusal; a stop it carries
    /// stays the route's stop.
    fn source_enum_failure(&self, error: SourceEnumCatalogError) -> Box<super::RunRefusal> {
        if let SourceEnumCatalogError::Native(native) = &error {
            if let Some(stop) = native.stop() {
                return self.refusal_of(stop.clone());
            }
        }
        source_enum_refusal(error)
    }

    /// A stop met outside a value read, as the run refusal that carries it.
    fn refusal_of(&self, stop: Stop) -> Box<super::RunRefusal> {
        super::call::stop_refusal(self.exec, stop)
    }

    pub(crate) fn from_admitted(
        types: &'a TypeEnvironment,
        catalog: &'a SourceEnumCatalog,
        permitted: bool,
        exec: &'a Exec<'a>,
    ) -> Self {
        Self {
            types,
            enums: EnumBacking::Admitted { catalog, permitted },
            own_package: "",
            world: None,
            canonical_writer: None,
            exec,
        }
    }

    pub(crate) fn with_canonical_writer(
        mut self,
        writer: &'a dyn Fn(&Value) -> Result<Json, WriteStop>,
    ) -> Self {
        self.canonical_writer = Some(writer);
        self
    }

    /// These forms for a unit whose own declarations live in `own_package`,
    /// over the call's object world.
    #[doc(hidden)]
    pub fn in_world(mut self, own_package: &'a str, world: Option<&'a World<'a>>) -> Self {
        self.own_package = own_package;
        self.world = world;
        self
    }

    /// Whether a value of `value_type` has a run value form. A declaration
    /// lookup that stops returns the stop as the run refusal that carries it.
    pub(crate) fn has_form(&self, value_type: &ValueType) -> Result<bool, Box<super::RunRefusal>> {
        self.has_form_visiting(value_type, true, &mut BTreeSet::new(), false)
    }

    pub(crate) fn has_form_scoped(
        &self,
        value_type: &ValueType,
    ) -> Result<bool, Box<super::RunRefusal>> {
        self.has_form_visiting(value_type, true, &mut BTreeSet::new(), true)
    }

    /// One exhaustive mapping from the checked type to its form: a
    /// population below the top level has none (FR-650 "Types with no form").
    ///
    /// The types are visited in order from an explicit heap stack, so a type
    /// of any depth runs on a small native stack.
    fn has_form_visiting<'c>(
        &'c self,
        value_type: &'c ValueType,
        top: bool,
        seen: &mut BTreeSet<NodeKey>,
        check_enums: bool,
    ) -> Result<bool, Box<super::RunRefusal>> {
        let mut pending: Vec<(&'c ValueType, bool)> = vec![(value_type, top)];
        while let Some((value_type, top)) = pending.pop() {
            self.bounds()
                .poll()
                .map_err(|stop| self.refusal_of(stop))?;
            match value_type {
                ValueType::Boolean
                | ValueType::Integer
                | ValueType::Int(_)
                | ValueType::Rational(_)
                | ValueType::Decimal(_)
                | ValueType::Float(_)
                | ValueType::Text(_)
                | ValueType::String
                | ValueType::Bytes
                | ValueType::JsonObject
                | ValueType::Uuid
                | ValueType::Timestamp
                | ValueType::Quantity(_)
                | ValueType::BoundedQuantity(_)
                | ValueType::CarriedQuantity(_)
                | ValueType::Reference(_) => {}
                ValueType::Enum(shape) => {
                    if check_enums {
                        self.source_enum_name(EnumQuery::Shape(shape))?;
                    }
                }
                ValueType::Option(payload) => pending.push((payload.payload(), false)),
                ValueType::Collection(collection) => pending.push((collection.element(), false)),
                ValueType::Map(map) => {
                    pending.push((map.values(), false));
                    pending.push((map.key(), false));
                }
                ValueType::Composite(key) => {
                    if !seen.insert(key.clone()) {
                        continue;
                    }
                    let Some(declaration) = self
                        .types
                        .composite(key, self.bounds(), self.storage())
                        .map_err(|stop| self.refusal_of(stop))?
                    else {
                        return Ok(false);
                    };
                    let mut children: Vec<&'c ValueType> = Vec::new();
                    match declaration.shape() {
                        CompositeShape::Record(fields) => {
                            for field in fields {
                                self.bounds()
                                    .poll()
                                    .map_err(|stop| self.refusal_of(stop))?;
                                children.push(field.value_type());
                            }
                        }
                        CompositeShape::Tuple(positions) => {
                            for position in positions {
                                self.bounds()
                                    .poll()
                                    .map_err(|stop| self.refusal_of(stop))?;
                                children.push(position);
                            }
                        }
                        CompositeShape::Union(members) => {
                            for member in members {
                                self.bounds()
                                    .poll()
                                    .map_err(|stop| self.refusal_of(stop))?;
                                for position in member.positions() {
                                    self.bounds()
                                        .poll()
                                        .map_err(|stop| self.refusal_of(stop))?;
                                    children.push(position);
                                }
                            }
                        }
                    }
                    for child in children.into_iter().rev() {
                        self.bounds()
                            .poll()
                            .map_err(|stop| self.refusal_of(stop))?;
                        pending.push((child, false));
                    }
                }
                ValueType::ClockReference => return Ok(false),
                ValueType::Population(_) => {
                    if !top {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    /// The Boolean-or-integer argument a bare JSON integer binds.
    pub(crate) fn bare_integer(
        &self,
        number: i64,
        value_type: &ValueType,
    ) -> Result<Value, ReadStop> {
        match value_type {
            ValueType::Boolean => match number {
                0 => Ok(Value::Boolean(false)),
                1 => Ok(Value::Boolean(true)),
                _ => Err(defect(
                    Code::InvalidRuntimeInput,
                    "invalid-value",
                    &Path::new(),
                )),
            },
            ValueType::Integer | ValueType::Int(_) => self.leaf(
                Value::Integer(Integer::from(number)),
                value_type,
                &Path::new(),
            ),
            _ => Err(defect(
                Code::InvalidRuntimeInput,
                "wrong-value-kind",
                &Path::new(),
            )),
        }
    }

    /// The value of `value_type` the object `form` spells.
    #[doc(hidden)]
    pub fn read(&self, form: &Json, value_type: &ValueType) -> Result<Value, ReadStop> {
        self.read_at(form, value_type, &mut Path::new())
    }

    #[implements("FR-650-AC-11", "FR-650-AC-13")]
    fn read_at(
        &self,
        form: &Json,
        value_type: &ValueType,
        path: &mut Path,
    ) -> Result<Value, ReadStop> {
        let base = path.0.len();
        let result = fsl_foundation::walk::fold(
            &mut ReadValues { forms: self, path },
            ReadNode::Value(form, value_type, ReadEdge::Root),
        );
        path.0.truncate(base);
        result.map(|out| match out {
            ReadOut::Value(value) => value,
            _ => unreachable!("root value"),
        })
    }

    fn read_leaf(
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
                let text = string_member(object, "text", path)?;
                Value::string(text, self.bounds(), self.storage())
                    .map_err(|stop| self.read_stop(stop, path))
            }
            ValueType::Bytes => {
                native(object, "bytes", &["text"], path)?;
                let text = string_member(object, "text", path)?;
                let bytes = read_bytes(text)
                    .ok_or_else(|| defect(Code::InvalidRuntimeInput, "invalid-value", path))?;
                let value = Value::bytes(&bytes, self.bounds(), self.storage())
                    .map_err(|stop| self.read_stop(stop, path))?;
                self.leaf(value, value_type, path)
            }
            ValueType::JsonObject => {
                native(object, "json_object", &["text"], path)?;
                let text = string_member(object, "text", path)?;
                let json = JsonObject::from_json_text(text, self.bounds(), self.storage())
                    .map(Value::JsonObject)
                    .map_err(|stop| self.read_stop(stop, path))?;
                self.leaf(json, value_type, path)
            }
            ValueType::Text(declared) => {
                native(object, "text", &["text"], path)?;
                let text = string_member(object, "text", path)?;
                let payload = TextPayload::construct(text, None, self.bounds(), self.storage())
                    .map_err(|stop| self.read_stop(stop, path))?;
                match filament_exact::admit_text(&payload, declared, self.bounds(), self.storage()) {
                    Outcome::Completed(text) => Ok(Value::Text(text)),
                    Outcome::Stopped(stop) => Err(self.read_stop(stop, path)),
                }
            }
            ValueType::Option(_) => Err(ReadStop::Fault("compound-read-has-frame")),
            ValueType::Collection(_) => Err(ReadStop::Fault("compound-read-has-frame")),
            ValueType::Enum(shape) => self.read_enum(object, shape, path),
            ValueType::Composite(_) => Err(ReadStop::Fault("compound-read-has-frame")),
            ValueType::Uuid => {
                native(object, "uuid", &["text"], path)?;
                filament_exact::Uuid::from_canonical_text(string_member(object, "text", path)?)
                    .map(Value::Uuid)
                    .map_err(|_| defect(Code::InvalidRuntimeInput, "invalid-value", path))
            }
            ValueType::Timestamp => {
                native(object, "timestamp", &["nanoseconds"], path)?;
                let text = string_member(object, "nanoseconds", path)?;
                filament_exact::Timestamp::from_canonical_text(text, self.bounds(), self.storage())
                    .map(Value::Timestamp)
                    .map_err(|stop| self.read_stop(stop, path))
            }
            ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_) => self.read_quantity(object, value_type, path),
            ValueType::Reference(declared) => self.read_reference(object, declared, path),
            ValueType::ClockReference => {
                Err(defect(Code::InvalidRuntimeInput, "wrong-value-kind", path))
            }
            ValueType::Population(_) => self.read_population(object, path),
            ValueType::Map(_) => Err(ReadStop::Fault("compound-read-has-frame")),
        }
    }

    /// A scalar the kernel's membership accepts, else `invalid-value`.
    fn leaf(&self, value: Value, value_type: &ValueType, path: &Path) -> Result<Value, ReadStop> {
        if self.admits(value_type, &value, path)? {
            Ok(value)
        } else {
            Err(defect(Code::InvalidRuntimeInput, "invalid-value", path))
        }
    }

    /// FR-650 "Quantity": `{"kind": "quantity", "unit": N, "magnitude": M}`,
    /// `M` a Rational or a Decimal object read as the exact normalized
    /// rational.
    fn read_quantity(
        &self,
        object: &Map<String, Json>,
        value_type: &ValueType,
        path: &mut Path,
    ) -> Result<Value, ReadStop> {
        native(object, "quantity", &["unit", "magnitude"], path)?;
        let (unit, carried) = match value_type {
            ValueType::Quantity(unit) => (unit.clone(), false),
            ValueType::BoundedQuantity(bounded) => (bounded.unit().clone(), false),
            ValueType::CarriedQuantity(carried) => (carried.unit().clone(), true),
            _ => return Err(ReadStop::Fault("quantity-slot")),
        };
        let name = string_member(object, "unit", path)?;
        if self.unit_named(name, path)?.as_ref() != Some(&unit) {
            return Err(wrong_kind_at(path, "unit"));
        }
        path.push("magnitude");
        let magnitude = self.read_magnitude(&object["magnitude"], carried, path);
        path.pop();
        let value = Value::Quantity(Quantity::new(magnitude?, unit));
        if self.admits(value_type, &value, path)? {
            Ok(value)
        } else {
            Err(defect_below(
                Code::InvalidRuntimeInput,
                "invalid-value",
                path,
                &["magnitude"],
            ))
        }
    }

    /// A quantity's magnitude: a Rational object, or, for a quantity that
    /// does not carry a Rational, also a Decimal object.
    fn read_magnitude(
        &self,
        form: &Json,
        rational_only: bool,
        path: &Path,
    ) -> Result<Rational, ReadStop> {
        let Some(object) = form.as_object() else {
            return Err(wrong_kind(path));
        };
        match object.get("kind").and_then(Json::as_str) {
            Some("rational") => rational_object(object, path, self.exec),
            Some("decimal") if !rational_only => decimal_object(object, path, self.exec)?
                .representation()
                .to_rational(self.bounds(), self.storage())
                .map_err(|stop| self.read_stop(stop, path)),
            _ => Err(wrong_kind(path)),
        }
    }

    /// The unit `name` names, by the registry's one public pair.
    fn unit_named(&self, name: &str, path: &Path) -> Result<Option<UnitId>, ReadStop> {
        fsl_semantics::model::observation::unit_id_named(
            self.types,
            self.own_package,
            name,
            self.bounds(),
            self.storage(),
        )
        .map_err(|stop| self.read_stop(stop, path))
    }

    /// The name of `unit`, by the registry's one public pair.
    fn unit_name(&self, unit: &UnitId) -> Result<Option<String>, Stop> {
        fsl_semantics::model::observation::unit_name_of(
            self.types,
            self.own_package,
            unit,
            self.bounds(),
            self.storage(),
        )
    }

    /// FR-650 "Identity reference": `{"population": P, "key": K}` or the
    /// identity triple `{"universe": U, "type": T, "object_identity": O}`.
    fn read_reference(
        &self,
        object: &Map<String, Json>,
        declared: &EffectiveId,
        path: &mut Path,
    ) -> Result<Value, ReadStop> {
        let payload = tagged(object, "reference", path)?;
        let Some(payload) = payload.as_object() else {
            return Err(wrong_kind_at(path, "reference"));
        };
        path.push("reference");
        let read = self.read_reference_payload(payload, declared, path);
        path.pop();
        read
    }

    fn read_reference_payload(
        &self,
        payload: &Map<String, Json>,
        declared: &EffectiveId,
        path: &mut Path,
    ) -> Result<Value, ReadStop> {
        let world = self.world.ok_or_else(no_snapshot)?;
        if payload.contains_key("population") || payload.contains_key("key") {
            identity_form::closed_object(payload, &["population", "key"], path)?;
            let population = string_member(payload, "population", path)?;
            let key = string_member(payload, "key", path)?;
            let population_key =
                fsl_semantics::model::key::PopulationKey::decode(population.to_owned());
            if world.objects.population_members(&population_key).is_none() {
                return Err(defect(
                    Code::InvalidRuntimeInput,
                    "wrong-role-mapping",
                    path,
                ));
            }
            let universe = (world.universe_of)(declared)
                .ok_or(ReadStop::Fault("reference-type-has-a-universe"))?;
            return world
                .objects
                .objects()
                .find(universe, key)
                .map(|found| Value::Reference(found.clone()))
                .ok_or_else(|| {
                    defect(
                        Code::DanglingReference,
                        "absent-target-in-complete-population",
                        path,
                    )
                });
        }
        identity_form::closed_object(payload, &["universe", "type", "object_identity"], path)?;
        path.push("universe");
        let universe =
            identity_form::read_universe(&payload["universe"], path, self.bounds(), self.storage())
                .map_err(|stop| self.read_stop(stop, path))?;
        path.pop();
        path.push("type");
        let object_type =
            identity_form::read_effective(&payload["type"], path, self.bounds(), self.storage())
                .map_err(|stop| self.read_stop(stop, path))?;
        path.pop();
        let identity = string_member(payload, "object_identity", path)?;
        let object = ObjectId::construct(identity.to_owned(), self.bounds(), self.storage())
            .map_err(|stop| match stop {
                Stop::Semantic(_) => defect_below(
                    Code::InvalidRuntimeInput,
                    "invalid-value",
                    path,
                    &["object_identity"],
                ),
                other => self.read_stop(other, path),
            })?;
        ObjectReference::construct(universe?, object_type?, object, self.bounds(), self.storage())
            .map(Value::Reference)
            .map_err(|stop| self.read_stop(stop, path))
    }

    /// FR-650 "Population argument": `{"population": P}` names a population
    /// of the call's snapshot.
    #[ix_trace_rs::string_edge]
    fn read_population(
        &self,
        object: &Map<String, Json>,
        path: &mut Path,
    ) -> Result<Value, ReadStop> {
        let world = self.world.ok_or_else(no_snapshot)?;
        let population = string_member(object, "population", path)?;
        if let Some(extra) = object.keys().find(|name| name.as_str() != "population") {
            return Err(defect_below(
                Code::InvalidRuntimeInput,
                "unknown-member",
                path,
                &[extra],
            ));
        }
        world
            .objects
            .population_binding(&fsl_semantics::model::key::PopulationKey::decode(
                population.to_owned(),
            ))
            .map(|binding| Value::Population(binding.population_id()))
            .ok_or_else(|| defect(Code::InvalidRuntimeInput, "wrong-role-mapping", path))
    }

    fn read_enum(
        &self,
        object: &Map<String, Json>,
        shape: &filament_exact::EnumShape,
        path: &mut Path,
    ) -> Result<Value, ReadStop> {
        let payload = variant_payload(object, path)?;
        let (name, variants) = self.enum_cases(shape)?;
        let named = string_member_of(payload, "type", path, "variant")?;
        if named != name {
            return Err(wrong_kind_at2(path, "variant", "type"));
        }
        let case = string_member_of(payload, "case", path, "variant")?;
        let (position, variant) = variants
            .variants()
            .enumerate()
            .find(|(_, variant)| variant.case() == case)
            .ok_or_else(|| invalid_at2(path, "variant", "case"))?;
        if payload.len() != 2 {
            return Err(unknown_member_at(
                path,
                "variant",
                payload,
                &["type", "case"],
            ));
        }
        let rank = u32::try_from(position).map_err(|_| ReadStop::Fault("enum-rank"))?;
        EnumMember::construct(variant.clone(), rank, self.bounds(), self.storage())
            .map(Value::Enum)
            .map_err(|stop| self.read_stop(stop, path))
    }

    /// The declared name and the variants, in rank order, of the enum `shape`:
    /// the unit's own enum by its declared name, else a model enum by the
    /// `ix://` identity of its declaration.
    fn enum_cases<'s>(
        &'s self,
        shape: &'s filament_exact::EnumShape,
    ) -> Result<(&'s str, &'s filament_exact::EnumShape), ReadStop> {
        let name = self
            .source_enum_name(EnumQuery::Shape(shape))
            .map_err(ReadStop::Refusal)?;
        let name = name
            .or_else(|| {
                shape
                    .variants()
                    .next()
                    .and_then(|variant| borrowed_model_declaration_name(variant.owner()))
            })
            .ok_or(ReadStop::Fault("enum-shape-has-a-declaration"))?;
        Ok((name, shape))
    }

    /// Source names are available only from the construction-selected backing.
    /// A model fallback is permitted only after the admitted catalog proves it.
    fn source_enum_name(
        &self,
        query: EnumQuery<'_>,
    ) -> Result<Option<&str>, Box<super::RunRefusal>> {
        match self.enums {
            EnumBacking::Checked(bindings) => {
                for binding in bindings {
                    self.bounds()
                        .poll()
                        .map_err(|stop| self.refusal_of(stop))?;
                    let matches = match query {
                        EnumQuery::Shape(shape) => binding_has_shape(binding, shape, self.bounds())
                            .map_err(|stop| self.refusal_of(stop))?,
                        EnumQuery::Variant(variant) => {
                            let mut found = false;
                            for member in binding.members() {
                                self.bounds()
                                    .poll()
                                    .map_err(|stop| self.refusal_of(stop))?;
                                if member.variant() == *variant {
                                    found = true;
                                    break;
                                }
                            }
                            found
                        }
                    };
                    if matches {
                        return Ok(Some(binding.name()));
                    }
                }
                Ok(None)
            }
            EnumBacking::Admitted { catalog, permitted } => {
                if !permitted {
                    return Err(source_enum_refusal(
                        SourceEnumCatalogError::MissingNativePermission,
                    ));
                }
                let mut ledger =
                    fsl_package_base::NativeLedger::new(self.bounds(), self.storage())
                        .map_err(|stop| self.refusal_of(stop))?;
                let budget = &mut ledger;
                let scope = match query {
                    EnumQuery::Shape(shape) => catalog.classify_shape(shape, budget),
                    EnumQuery::Variant(variant) => catalog.classify_variant(variant, budget),
                }
                .map_err(|error| self.source_enum_failure(error))?;
                match scope {
                    EnumScope::NamedSource { name } => Ok(Some(name)),
                    EnumScope::Model { name } => Ok(Some(name)),
                    EnumScope::Missing => Err(source_enum_refusal(
                        SourceEnumCatalogError::MissingIdentityWitness,
                    )),
                    EnumScope::UnsupportedSourceScope { index, .. } => Err(
                        self.source_enum_failure(catalog.unsupported_scope_refusal(index, budget)),
                    ),
                }
            }
        }
    }

    /// The declaration the payload's `type` names, which must conform to the
    /// declared type.
    fn named_declaration(
        &self,
        payload: &Map<String, Json>,
        declared: &NodeKey,
        path: &mut Path,
        tag: &'static str,
    ) -> Result<NodeKey, ReadStop> {
        let named = string_member_of(payload, "type", path, tag)?;
        let (bounds, storage) = (self.bounds(), self.storage());
        let routed = |stop| self.read_stop(stop, path);
        let Some(candidate) = self
            .types
            .composites()
            .find(|candidate| declaration_name(candidate) == named)
        else {
            return Err(wrong_kind_at2(path, tag, "type"));
        };
        let own = candidate.key();
        // Composite conformance excludes unions even reflexively; exact
        // identity still admits a value of its declared union.
        let exact_union = own == *declared
            && matches!(
                candidate.shape(),
                filament_semantic_value::declaration::CompositeShape::Union(_)
            );
        if exact_union
            || self
                .types
                .composite_conforms(&own, declared, bounds, storage)
                .map_err(routed)?
        {
            Ok(own)
        } else {
            Err(wrong_kind_at2(path, tag, "type"))
        }
    }

    /// The run value form of `value`.
    ///
    /// The value is written from an explicit heap stack of tasks, so a value
    /// of any depth runs on a small native stack.
    pub(crate) fn write(&self, value: &Value) -> Result<Json, WriteStop> {
        /// One step of the write. A `Value` or `Slot` task pushes the form
        /// it writes onto the results; every other task folds the forms its
        /// children left on the results into one.
        enum Task<'a> {
            Value(&'a Value),
            Slot(&'a FieldValue, Presence),
            Present,
            Collection(CollectionKind, usize),
            MapKeys(Vec<(&'a Value, &'a Value)>),
            MapEntries(Vec<Json>),
            Record(Json, Vec<String>),
            Tuple(Json, usize),
            Union(Json, Json, usize),
        }
        fn take(results: &mut Vec<Json>, count: usize) -> Vec<Json> {
            let at = results.len().saturating_sub(count);
            results.split_off(at)
        }

        let mut tasks = vec![Task::Value(value)];
        let mut results: Vec<Json> = Vec::new();
        while let Some(task) = tasks.pop() {
            self.bounds()
                .poll()
                .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?;
            match task {
                Task::Value(value) => {
                    let leaf = match value {
                        Value::Option(option) => {
                            match option.payload() {
                                None => results.push(json!({"absent": {}})),
                                Some(payload) => {
                                    tasks.push(Task::Present);
                                    tasks.push(Task::Value(payload));
                                }
                            }
                            continue;
                        }
                        Value::Collection(collection) => {
                            let elements = collection.elements();
                            tasks.push(Task::Collection(
                                collection.collection_type().kind(),
                                elements.len(),
                            ));
                            for element in elements.iter().rev() {
                                self.bounds()
                                    .poll()
                                    .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?;
                                tasks.push(Task::Value(element));
                            }
                            continue;
                        }
                        Value::Map(map) => {
                            // FR-650's run form sorts by the RFC 8785 bytes
                            // of the normalized key form. Semantic walks use
                            // FR-144 order.
                            let mut entries: Vec<(&Value, &Value)> = Vec::new();
                            for (key, value) in map.entries() {
                                self.bounds()
                                    .poll()
                                    .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?;
                                entries.push((key, value));
                            }
                            let mut fold_entries = Vec::with_capacity(entries.len());
                            for (key, value) in &entries {
                                self.bounds().poll().map_err(|stop| {
                                    WriteStop::Refusal(self.refusal_of(stop))
                                })?;
                                fold_entries.push((*key, *value));
                            }
                            tasks.push(Task::MapKeys(fold_entries));
                            for (key, _) in entries.iter().rev() {
                                self.bounds()
                                    .poll()
                                    .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?;
                                tasks.push(Task::Value(key));
                            }
                            continue;
                        }
                        Value::Composite(composite) => {
                            let declaration = self
                                .types
                                .composite(composite.declaration(), self.bounds(), self.storage())
                                .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?
                                .ok_or(WriteStop::Fault("composite-declaration"))?;
                            match declaration.shape() {
                                CompositeShape::Record(fields) => {
                                    if fields.len() != composite.slots().len() {
                                        return Err(WriteStop::Fault("record-slots-match-fields"));
                                    }
                                    let mut field_names = Vec::new();
                                    for field in fields {
                                        self.bounds().poll().map_err(|stop| {
                                            WriteStop::Refusal(self.refusal_of(stop))
                                        })?;
                                        field_names.push(field.name().to_owned());
                                    }
                                    tasks.push(Task::Record(
                                        json!(declaration_name(declaration)),
                                        field_names,
                                    ));
                                    for (field, slot) in
                                        fields.iter().zip(composite.slots()).rev()
                                    {
                                        self.bounds().poll().map_err(|stop| {
                                            WriteStop::Refusal(self.refusal_of(stop))
                                        })?;
                                        tasks.push(Task::Slot(slot, field.presence()));
                                    }
                                }
                                CompositeShape::Tuple(_) => {
                                    tasks.push(Task::Tuple(
                                        json!(declaration_name(declaration)),
                                        composite.slots().len(),
                                    ));
                                    for slot in composite.slots().iter().rev() {
                                        self.bounds().poll().map_err(|stop| {
                                            WriteStop::Refusal(self.refusal_of(stop))
                                        })?;
                                        tasks.push(Task::Slot(slot, Presence::Required));
                                    }
                                }
                                CompositeShape::Union(_) => {
                                    return Err(WriteStop::Fault("union-value-is-not-a-composite"));
                                }
                            }
                            continue;
                        }
                        Value::Union(union) => {
                            let key = union.declaration();
                            let (bounds, storage) = (self.bounds(), self.storage());
                            let routed = |stop| WriteStop::Refusal(self.refusal_of(stop));
                            let declaration =
                                match self.types.composite(key, bounds, storage).map_err(routed)? {
                                    Some(declaration) => Some(declaration),
                                    None => match self.types.union_handle(key.clone()) {
                                        Some(handle) => self
                                            .types
                                            .composite(&handle, bounds, storage)
                                            .map_err(routed)?,
                                        None => None,
                                    },
                                }
                                .ok_or(WriteStop::Fault("union-declaration"))?;
                            let payload = union.payload();
                            tasks.push(Task::Union(
                                json!(declaration_name(declaration)),
                                json!(union.member().identifier()),
                                payload.len(),
                            ));
                            for component in payload.iter().rev() {
                                self.bounds().poll().map_err(|stop| {
                                    WriteStop::Refusal(self.refusal_of(stop))
                                })?;
                                tasks.push(Task::Value(component));
                            }
                            continue;
                        }
                        leaf => self.write_leaf(leaf)?,
                    };
                    results.push(leaf);
                }
                Task::Slot(slot, presence) => match (slot, presence) {
                    (FieldValue::Present(held), Presence::Required) => {
                        tasks.push(Task::Value(held));
                    }
                    (FieldValue::Present(held), Presence::Optional) => {
                        tasks.push(Task::Present);
                        tasks.push(Task::Value(held));
                    }
                    (FieldValue::Absent, _) => results.push(json!({"absent": {}})),
                    (FieldValue::Null, _) => return Err(WriteStop::NoForm),
                },
                Task::Present => {
                    let inner = results.pop().ok_or(WriteStop::Fault("write-has-a-form"))?;
                    results.push(single("present", inner));
                }
                Task::Collection(kind, count) => {
                    let mut items = take(&mut results, count);
                    if matches!(kind, CollectionKind::Set | CollectionKind::Bag) {
                        let mut keyed = Vec::new();
                        for item in items {
                            self.bounds().poll().map_err(|stop| {
                                WriteStop::Refusal(self.refusal_of(stop))
                            })?;
                            let key = order_key(&item, self.bounds())
                                .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?;
                            keyed.push((key, item));
                        }
                        pollable_stable_sort_by(&mut keyed, self.bounds(), |left, right| {
                            left.0.cmp(&right.0)
                        })
                        .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?;
                        items = Vec::with_capacity(keyed.len());
                        for (_, item) in keyed {
                            self.bounds().poll().map_err(|stop| {
                                WriteStop::Refusal(self.refusal_of(stop))
                            })?;
                            items.push(item);
                        }
                    }
                    let mut object = Map::new();
                    object.insert(collection_tag(kind).to_owned(), Json::Array(items));
                    results.push(Json::Object(object));
                }
                Task::MapKeys(entries) => {
                    let forms = take(&mut results, entries.len());
                    let mut keyed = Vec::with_capacity(forms.len());
                    for (form, (_, value)) in forms.into_iter().zip(entries) {
                        self.bounds().poll().map_err(|stop| {
                            WriteStop::Refusal(self.refusal_of(stop))
                        })?;
                        let key = order_key(&form, self.bounds())
                            .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?;
                        keyed.push((key, form, value));
                    }
                    pollable_stable_sort_by(&mut keyed, self.bounds(), |left, right| {
                        left.0.cmp(&right.0)
                    })
                    .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?;
                    let mut keys = Vec::with_capacity(keyed.len());
                    let mut values = Vec::with_capacity(keyed.len());
                    for (_, form, value) in keyed {
                        self.bounds().poll().map_err(|stop| {
                            WriteStop::Refusal(self.refusal_of(stop))
                        })?;
                        keys.push(form);
                        values.push(value);
                    }
                    tasks.push(Task::MapEntries(keys));
                    for value in values.into_iter().rev() {
                        self.bounds().poll().map_err(|stop| {
                            WriteStop::Refusal(self.refusal_of(stop))
                        })?;
                        tasks.push(Task::Value(value));
                    }
                }
                Task::MapEntries(keys) => {
                    let values = take(&mut results, keys.len());
                    let mut entries = Vec::with_capacity(keys.len());
                    for (key, value) in keys.into_iter().zip(values) {
                        self.bounds().poll().map_err(|stop| {
                            WriteStop::Refusal(self.refusal_of(stop))
                        })?;
                        entries.push(pair([("key", key), ("value", value)]));
                    }
                    results.push(single("map", Json::Array(entries)));
                }
                Task::Record(name, field_names) => {
                    let forms = take(&mut results, field_names.len());
                    let mut members = Map::new();
                    for (field, form) in field_names.into_iter().zip(forms) {
                        self.bounds().poll().map_err(|stop| {
                            WriteStop::Refusal(self.refusal_of(stop))
                        })?;
                        members.insert(field, form);
                    }
                    results.push(single(
                        "record",
                        pair([("type", name), ("fields", Json::Object(members))]),
                    ));
                }
                Task::Tuple(name, count) => {
                    let components = take(&mut results, count);
                    results.push(single(
                        "tuple",
                        pair([("type", name), ("components", Json::Array(components))]),
                    ));
                }
                Task::Union(name, case, count) => {
                    let components = take(&mut results, count);
                    let mut payload = Map::new();
                    payload.insert("type".to_owned(), name);
                    payload.insert("case".to_owned(), case);
                    if !components.is_empty() {
                        payload.insert("components".to_owned(), Json::Array(components));
                    }
                    results.push(single("variant", Json::Object(payload)));
                }
            }
        }
        results.pop().ok_or(WriteStop::Fault("write-has-a-form"))
    }

    /// The form of a value that holds no other value.
    fn write_leaf(&self, value: &Value) -> Result<Json, WriteStop> {
        Ok(match value {
            Value::Boolean(held) => json!({"boolean": held}),
            Value::Integer(held) => json!({"integer": self.integer_text(held)?}),
            Value::Rational(held) => json!({
                "kind": "rational",
                "numerator": self.integer_text(held.numerator())?,
                "denominator": self.integer_text(held.denominator())?,
            }),
            Value::Decimal(held) => json!({
                "kind": "decimal",
                "coefficient": self.integer_text(held.representation().coefficient())?,
                "scale": held.representation().scale().to_string(),
            }),
            Value::Float(held) => {
                let (kind, digits) = match held.width() {
                    IeeeWidth::Binary32 => ("float32", 8),
                    IeeeWidth::Binary64 => ("float64", 16),
                };
                json!({"kind": kind, "bits": format!("{:0digits$x}", held.bits())})
            }
            Value::String(held) => json!({"kind": "string", "text": held.as_str()}),
            Value::Text(held) => json!({"kind": "text", "text": held.retained()}),
            Value::Bytes(held) => json!({"kind": "bytes", "text": bytes_text(held.as_slice())}),
            Value::JsonObject(held) => {
                json!({"kind": "json_object", "text": held.canonical_text()})
            }
            Value::Enum(member) => {
                let name = self
                    .source_enum_name(EnumQuery::Variant(member.variant()))
                    .map_err(WriteStop::Refusal)?
                    .or_else(|| borrowed_model_declaration_name(member.variant().owner()))
                    .ok_or(WriteStop::Fault("enum-member-has-a-declaration"))?;
                json!({"variant": {"type": name, "case": member.variant().case()}})
            }
            Value::Uuid(held) => json!({"kind": "uuid", "text": held.to_string()}),
            Value::Timestamp(held) => {
                json!({"kind": "timestamp", "nanoseconds": held.nanoseconds().to_string()})
            }
            Value::Quantity(held) => {
                let name = self
                    .unit_name(held.unit())
                    .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?
                    .ok_or(WriteStop::Fault("quantity-unit-has-a-name"))?;
                json!({
                    "kind": "quantity",
                    "unit": name,
                    "magnitude": {
                        "kind": "rational",
                        "numerator": self.integer_text(held.magnitude().numerator())?,
                        "denominator": self.integer_text(held.magnitude().denominator())?,
                    },
                })
            }
            Value::Reference(reference) => reference_form(reference),
            Value::ClockReference(_) => return Err(WriteStop::NoForm),
            Value::Population(id) => {
                let world = self.world.ok_or(WriteStop::NoForm)?;
                let binding = world
                    .objects
                    .resolve_population(id.clone())
                    .ok_or(WriteStop::Fault("population-has-a-binding"))?;
                let mut members = Vec::new();
                for key in binding.members().keys() {
                    self.bounds()
                        .poll()
                        .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?;
                    let object =
                        ObjectId::construct(key.object.clone(), self.bounds(), self.storage())
                            .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?;
                    let reference = ObjectReference::construct(
                        key.universe.clone(),
                        key.type_identity.clone(),
                        object,
                        self.bounds(),
                        self.storage(),
                    )
                    .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?;
                    let form = reference_form(&reference);
                    let key = order_key(&form, self.bounds())
                        .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?;
                    members.push((key, form));
                }
                pollable_stable_sort_by(&mut members, self.bounds(), |left, right| {
                    left.0.cmp(&right.0)
                })
                .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?;
                let mut ordered = Vec::with_capacity(members.len());
                for (_, form) in members {
                    self.bounds()
                        .poll()
                        .map_err(|stop| WriteStop::Refusal(self.refusal_of(stop)))?;
                    ordered.push(form);
                }
                json!({"set": ordered})
            }
            Value::Option(_)
            | Value::Collection(_)
            | Value::Map(_)
            | Value::Composite(_)
            | Value::Union(_)
            | Value::UnavailableSequenceOccurrence => {
                return Err(WriteStop::Fault("leaf-holds-no-value"))
            }
        })
    }
}

/// The RFC 8785 bytes a set or bag orders its element by (FR-650): the
/// element's form with every Decimal normalized.
/// The name a composite declaration is spelled by: its `ix://` identity when
/// a selected model declares it, else its declared name.
fn declaration_name(
    declaration: &filament_semantic_value::declaration::CompositeDeclaration,
) -> String {
    model_declaration_name(&declaration.key()).unwrap_or_else(|| declaration.name().to_owned())
}

/// The `ix://<package>/<artifact id>` name of a declaration a selected model
/// declares: the node string of its structural node id (FR-650 "Declaration
/// names").
fn model_declaration_name(owner: &NodeKey) -> Option<String> {
    borrowed_model_declaration_name(owner).map(str::to_owned)
}

#[ix_trace_rs::string_edge]
fn borrowed_model_declaration_name(owner: &NodeKey) -> Option<&str> {
    use filament_exact::PathSegmentView;
    let view = owner.view();
    let mut segments = view.path();
    match (
        segments.next(),
        segments.next(),
        segments.next(),
        segments.next(),
    ) {
        (
            Some(PathSegmentView::Text(_)),
            Some(PathSegmentView::Text(_)),
            Some(PathSegmentView::Text(node)),
            None,
        ) if node.starts_with("ix://") => Some(node),
        _ => None,
    }
}

fn source_enum_refusal(error: SourceEnumCatalogError) -> Box<super::RunRefusal> {
    Box::new(super::RunRefusal::SourceEnum(Box::new(error)))
}

/// A Reference result in the identity-reference form: the returned
/// reference's own universe, most-specific type and object identity.
pub(crate) fn reference_form(reference: &ObjectReference) -> Json {
    json!({"reference": {
        "universe": identity_form::universe_form(reference.universe()),
        "type": identity_form::effective_form(reference.object_type()),
        "object_identity": reference.object().as_str(),
    }})
}

/// `{name: value}`, moving `value` in: `json!` would serialize it again, once
/// per level of a deep value.
fn single(name: &str, value: Json) -> Json {
    pair([(name, value)])
}

/// Stable merge sort that polls the caller's route bounds at each comparison.
fn pollable_stable_sort_by<T>(
    values: &mut Vec<T>,
    bounds: &filament_exact::Bounds,
    compare: impl Fn(&T, &T) -> std::cmp::Ordering,
) -> Result<(), Stop> {
    let length = values.len();
    if length < 2 {
        return bounds.poll();
    }
    let mut order = Vec::with_capacity(length);
    for index in 0..length {
        bounds.poll()?;
        order.push(index);
    }
    let mut scratch = Vec::with_capacity(length);
    for _ in 0..length {
        bounds.poll()?;
        scratch.push(0);
    }
    let mut width = 1_usize;
    while width < length {
        let mut start = 0;
        while start < length {
            let middle = start.saturating_add(width).min(length);
            let end = middle.saturating_add(width).min(length);
            let (mut left, mut right, mut out) = (start, middle, start);
            while left < middle && right < end {
                bounds.poll()?;
                if compare(&values[order[left]], &values[order[right]])
                    != std::cmp::Ordering::Greater
                {
                    scratch[out] = order[left];
                    left += 1;
                } else {
                    scratch[out] = order[right];
                    right += 1;
                }
                out += 1;
            }
            while left < middle {
                bounds.poll()?;
                scratch[out] = order[left];
                left += 1;
                out += 1;
            }
            while right < end {
                bounds.poll()?;
                scratch[out] = order[right];
                right += 1;
                out += 1;
            }
            start = end;
        }
        std::mem::swap(&mut order, &mut scratch);
        width = width.saturating_mul(2);
        if width == usize::MAX {
            break;
        }
    }
    let mut slots = Vec::with_capacity(length);
    for value in values.drain(..) {
        bounds.poll()?;
        slots.push(Some(value));
    }
    for index in order {
        bounds.poll()?;
        values.push(slots[index].take().expect("every sorted index is unique"));
    }
    Ok(())
}

/// An object of `members`, moved in rather than serialized (see [`single`]).
fn pair<const N: usize>(members: [(&str, Json); N]) -> Json {
    Json::Object(
        members
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value))
            .collect(),
    )
}

fn order_key(form: &Json, bounds: &filament_exact::Bounds) -> Result<Vec<u8>, Stop> {
    let mut normalized = clone_form(form, bounds)?;
    normalize_decimals(&mut normalized, bounds)?;
    let text = print_form(&normalized, bounds)?;
    fsl_foundation::node_wire::discard_node_json(normalized);
    Ok(text.into_bytes())
}

/// A copy of `form`, built from an explicit stack so a form of any depth
/// runs on a small native stack.
fn clone_form(form: &Json, bounds: &filament_exact::Bounds) -> Result<Json, Stop> {
    /// What is left to copy: a source value, or the container to close.
    enum Task<'a> {
        Copy(&'a Json),
        CloseArray(usize),
        CloseObject(&'a Map<String, Json>),
    }
    let mut tasks = vec![Task::Copy(form)];
    let mut done: Vec<Json> = Vec::new();
    while let Some(task) = tasks.pop() {
        bounds.poll()?;
        match task {
            Task::Copy(Json::Array(items)) => {
                tasks.push(Task::CloseArray(items.len()));
                for item in items.iter().rev() {
                    bounds.poll()?;
                    tasks.push(Task::Copy(item));
                }
            }
            Task::Copy(Json::Object(members)) => {
                tasks.push(Task::CloseObject(members));
                for value in members.values().rev() {
                    bounds.poll()?;
                    tasks.push(Task::Copy(value));
                }
            }
            Task::Copy(scalar) => done.push(scalar.clone()),
            Task::CloseArray(length) => {
                let items = done.split_off(done.len() - length);
                done.push(Json::Array(items));
            }
            Task::CloseObject(source) => {
                let values = done.split_off(done.len() - source.len());
                let mut object = Map::new();
                for (name, value) in source.keys().zip(values) {
                    bounds.poll()?;
                    object.insert(name.clone(), value);
                }
                done.push(Json::Object(object));
            }
        }
    }
    Ok(done.pop().unwrap_or(Json::Null))
}

/// `form` as compact JSON text, written from an explicit stack.
fn print_form(form: &Json, bounds: &filament_exact::Bounds) -> Result<String, Stop> {
    /// What is left to write: a value, or the punctuation after one.
    enum Piece<'a> {
        Value(&'a Json),
        Text(&'static str),
        Name(&'a String),
    }
    let mut out = String::new();
    let mut pending = vec![Piece::Value(form)];
    while let Some(piece) = pending.pop() {
        bounds.poll()?;
        match piece {
            Piece::Text(text) => out.push_str(text),
            Piece::Name(name) => out.push_str(&Json::String(name.clone()).to_string()),
            Piece::Value(Json::Object(members)) => {
                out.push('{');
                pending.push(Piece::Text("}"));
                for (index, (name, member)) in members.iter().enumerate().rev() {
                    bounds.poll()?;
                    pending.push(Piece::Value(member));
                    pending.push(Piece::Text(":"));
                    pending.push(Piece::Name(name));
                    if index > 0 {
                        pending.push(Piece::Text(","));
                    }
                }
            }
            Piece::Value(Json::Array(items)) => {
                out.push('[');
                pending.push(Piece::Text("]"));
                for (index, item) in items.iter().enumerate().rev() {
                    bounds.poll()?;
                    pending.push(Piece::Value(item));
                    if index > 0 {
                        pending.push(Piece::Text(","));
                    }
                }
            }
            Piece::Value(scalar) => out.push_str(&scalar.to_string()),
        }
    }
    Ok(out)
}

/// FR-106's canonical lowercase hexadecimal spelling of a Bytes payload.
fn bytes_text(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut text = String::with_capacity(bytes.len().saturating_mul(2));
    for byte in bytes {
        text.push(char::from(HEX[usize::from(*byte >> 4)]));
        text.push(char::from(HEX[usize::from(*byte & 0x0f)]));
    }
    text
}

/// Parse only FR-106's canonical lowercase, even-length hexadecimal payload.
fn read_bytes(text: &str) -> Option<Vec<u8>> {
    if !text.len().is_multiple_of(2)
        || !text
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
    {
        return None;
    }
    text.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| {
            let high = u8::from_str_radix(std::str::from_utf8(&pair[..1]).ok()?, 16).ok()?;
            let low = u8::from_str_radix(std::str::from_utf8(&pair[1..]).ok()?, 16).ok()?;
            Some((high << 4) | low)
        })
        .collect()
}

/// Rewrite each Decimal object inside `form` with its trailing zeros
/// stripped and its scale lowered by as many.
#[ix_trace_rs::string_edge]
fn normalize_decimals(form: &mut Json, bounds: &filament_exact::Bounds) -> Result<(), Stop> {
    let mut pending = vec![form];
    while let Some(form) = pending.pop() {
        bounds.poll()?;
        match form {
            Json::Object(object) => {
                let is_decimal = object.get("kind") == Some(&json!("decimal"));
                if is_decimal {
                    let parts = match (object.get("coefficient"), object.get("scale")) {
                        (Some(Json::String(coefficient)), Some(Json::String(scale))) => scale
                            .parse::<u32>()
                            .ok()
                            .map(|scale| (coefficient.clone(), scale)),
                        _ => None,
                    };
                    if let Some((mut coefficient, mut scale)) = parts {
                        if coefficient == "0" {
                            scale = 0;
                        }
                        while scale > 0 && coefficient.len() > 1 && coefficient.ends_with('0') {
                            bounds.poll()?;
                            coefficient.pop();
                            scale -= 1;
                        }
                        object.insert("coefficient".to_owned(), Json::String(coefficient));
                        object.insert("scale".to_owned(), Json::String(scale.to_string()));
                    }
                }
                for value in object.values_mut() {
                    bounds.poll()?;
                    pending.push(value);
                }
            }
            Json::Array(items) => {
                for item in items.iter_mut() {
                    bounds.poll()?;
                    pending.push(item);
                }
            }
            Json::Null | Json::Bool(_) | Json::Number(_) | Json::String(_) => {}
        }
    }
    Ok(())
}

/// A kernel stop met while reading the value at `path`; see
/// [`Forms::read_stop`].
fn read_stop(exec: &Exec, stop: Stop, path: &Path) -> ReadStop {
    match stop {
        Stop::Semantic(_) => defect(Code::InvalidRuntimeInput, "invalid-value", path),
        other => ReadStop::Refusal(super::call::stop_refusal(exec, other)),
    }
}

/// The collection kind the form tag `tag` names.
pub(crate) fn collection_kind(tag: &str) -> Option<CollectionKind> {
    fsl_semantics::model::observation::collection_kind_of_tag(tag)
}

fn collection_tag(kind: CollectionKind) -> &'static str {
    fsl_semantics::model::observation::collection_tag(kind)
}

/// The first element, in array order, that equals an earlier one by the
/// canonical key FR-149 `=` agrees with. `None` when the elements are
/// distinct.
fn first_duplicate(
    elements: &[Value],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<usize>, Stop> {
    for (index, element) in elements.iter().enumerate() {
        for earlier in &elements[..index] {
            if filament_exact::compare_keys(earlier, element, bounds, storage)?
                == Some(std::cmp::Ordering::Equal)
            {
                return Ok(Some(index));
            }
        }
    }
    Ok(None)
}

/// The JSON pointer of the position being read, as segments.
#[derive(Clone)]
pub(crate) struct Path(Vec<String>);

impl Path {
    pub(crate) fn new() -> Self {
        Self(Vec::new())
    }

    pub(crate) fn push(&mut self, segment: &str) {
        self.0.push(segment.to_owned());
    }

    pub(crate) fn pop(&mut self) {
        self.0.pop();
    }

    fn pointer(&self) -> String {
        self.0
            .iter()
            .map(|segment| format!("/{}", segment.replace('~', "~0").replace('/', "~1")))
            .collect()
    }

    fn pointer_with(&self, segments: &[&str]) -> String {
        let mut path = Self(self.0.clone());
        for segment in segments {
            path.push(segment);
        }
        path.pointer()
    }
}

/// The defect of the first unit bound a quantity inside the argument `value`
/// violates (FSpec FR-154 "Unit bounds"), its pointer spelled as `value`'s
/// run form spells the path. `supplied` is the run form the value was read
/// from and the forms that read it, whose positions name the elements of a
/// set, bag or map; with the canonical form the caller wrote, the pointer is
/// spelled in that form instead.
#[implements("FR-650-AC-24", "FR-650-AC-25")]
#[doc(hidden)]
pub fn unit_bound_defect(
    bounds: &CompositeBounds,
    types: &TypeEnvironment,
    value: &Value,
    supplied: Option<(&Forms<'_>, &Json, Option<&Json>)>,
    route: (&filament_exact::Bounds, &filament_exact::StorageBudget),
) -> Result<Option<ArgumentDefect>, UnitBoundStop> {
    let (value_bounds, storage) = route;
    let Some((bound, steps)) = bounds
        .violation(value, types, value_bounds, storage)
        .map_err(UnitBoundStop::Stopped)?
    else {
        return Ok(None);
    };
    let mut path = Path::new();
    let mut held = Some(value);
    let mut wire = supplied.map(|(_, wire, _)| wire);
    // Whether the supplied `item` reads as `element`. A read that refuses is
    // no match; a read that stops carries its stop.
    let reads = |item: &Json,
                 value_type: &ValueType,
                 element: &Value|
     -> Result<bool, UnitBoundStop> {
        let Some((forms, _, _)) = supplied else {
            return Ok(false);
        };
        let read = match forms.read(item, value_type) {
            Ok(read) => read,
            Err(ReadStop::Refusal(refusal))
                if matches!(
                    *refusal,
                    super::RunRefusal::Stopped(_)
                        | super::RunRefusal::KernelStop(_)
                        | super::RunRefusal::Cancelled(_)
                ) =>
            {
                return Err(UnitBoundStop::Refused(refusal))
            }
            Err(_) => return Ok(false),
        };
        match filament_exact::member_equal(&read, element, value_bounds, storage) {
            Outcome::Completed(equal) => Ok(equal),
            Outcome::Stopped(stop) => Err(UnitBoundStop::Stopped(stop)),
        }
    };
    // The position, among the `items` the caller supplied, of the first that
    // `matches` reads as the element the value holds at `index`; `index`
    // when no supplied form is at hand.
    let position = |items: Option<&Json>,
                    index: usize,
                    matches: &dyn Fn(&Json) -> Result<bool, UnitBoundStop>|
     -> Result<usize, UnitBoundStop> {
        if let Some(items) = items.and_then(Json::as_array) {
            for (at, item) in items.iter().enumerate() {
                if matches(item)? {
                    return Ok(at);
                }
            }
        }
        Ok(index)
    };
    for step in &steps {
        let mut optional = false;
        let Some(current) = held else {
            return Ok(None);
        };
        let (segments, next): (Vec<String>, Option<&Value>) = match (current, step) {
            (Value::Composite(composite), step) => {
                let Some(declaration) = types
                    .composite(composite.declaration(), value_bounds, storage)
                    .map_err(UnitBoundStop::Stopped)?
                else {
                    return Ok(None);
                };
                let (segments, slot) = match (declaration.shape(), step) {
                    (CompositeShape::Record(fields), PathStep::Field(name)) => {
                        let Some(slot) = fields.iter().position(|field| field.name() == name)
                        else {
                            return Ok(None);
                        };
                        optional = fields[slot].presence() != Presence::Required;
                        (["record", "fields", name.as_str()].map(str::to_owned), slot)
                    }
                    (_, PathStep::Index(index)) => (
                        [
                            "tuple".to_owned(),
                            "components".to_owned(),
                            index.to_string(),
                        ],
                        *index,
                    ),
                    _ => return Ok(None),
                };
                let next = match composite.slots().get(slot) {
                    Some(FieldValue::Present(inner)) => Some(inner),
                    Some(_) => None,
                    None => return Ok(None),
                };
                (segments.to_vec(), next)
            }
            (Value::Union(union), PathStep::Index(index)) => (
                vec![
                    "variant".to_owned(),
                    "components".to_owned(),
                    index.to_string(),
                ],
                union.payload().get(*index),
            ),
            (Value::Option(option), PathStep::OptionValue) => {
                (vec!["present".to_owned()], option.payload())
            }
            (Value::Collection(collection), PathStep::Index(index)) => {
                let kind = collection.collection_type().kind();
                let Some(element) = collection.elements().get(*index) else {
                    return Ok(None);
                };
                let tag = collection_tag(kind);
                let at = if matches!(kind, CollectionKind::Set | CollectionKind::Bag) {
                    position(wire.and_then(|wire| wire.get(tag)), *index, &|item| {
                        reads(item, collection.collection_type().element(), element)
                    })?
                } else {
                    *index
                };
                (vec![tag.to_owned(), at.to_string()], Some(element))
            }
            (Value::Map(map), PathStep::Index(index)) => {
                let Some((key, element)) = map.entries().get(*index) else {
                    return Ok(None);
                };
                let at = position(wire.and_then(|wire| wire.get("map")), *index, &|entry| {
                    match entry.get("key") {
                        Some(item) => reads(item, map.map_type().key(), key),
                        None => Ok(false),
                    }
                })?;
                (
                    vec!["map".to_owned(), at.to_string(), "value".to_owned()],
                    Some(element),
                )
            }
            _ => return Ok(None),
        };
        for segment in &segments {
            path.push(segment);
            wire = wire.and_then(|wire| match segment.parse::<usize>() {
                Ok(index) if wire.is_array() => wire.get(index),
                _ => wire.get(segment.as_str()),
            });
        }
        if optional {
            path.push("present");
            wire = wire.and_then(|wire| wire.get("present"));
        }
        held = next;
    }
    let path = match supplied {
        Some((_, read, Some(written))) => {
            canonical::canonical_pointer(written, read, &path.pointer())
        }
        _ => path.pointer(),
    };
    let spelled = bound
        .canonical_bound(value_bounds, storage)
        .map_err(UnitBoundStop::Stopped)?;
    Ok(Some(ArgumentDefect {
        code: Code::InvalidRuntimeInput,
        cause: "invalid-value",
        path,
        unit_bound: Some(Box::new(UnitBoundDefect {
            constraint: bound.constraint.node.clone(),
            keyword: bound.keyword(),
            bound: spelled,
        })),
    }))
}

/// Why locating a unit bound defect did not finish.
#[derive(Debug)]
#[doc(hidden)]
pub enum UnitBoundStop {
    /// The route stopped.
    Stopped(Stop),
    /// Re-reading a supplied element stopped; the refusal carries the stop.
    Refused(Box<super::RunRefusal>),
}

pub(crate) fn defect(code: Code, cause: &'static str, path: &Path) -> ReadStop {
    ReadStop::Defect(ArgumentDefect {
        code,
        cause,
        path: path.pointer(),
        unit_bound: None,
    })
}

pub(crate) fn defect_below(
    code: Code,
    cause: &'static str,
    path: &Path,
    below: &[&str],
) -> ReadStop {
    ReadStop::Defect(ArgumentDefect {
        code,
        cause,
        path: path.pointer_with(below),
        unit_bound: None,
    })
}

pub(crate) fn wrong_kind(path: &Path) -> ReadStop {
    defect(Code::InvalidRuntimeInput, "wrong-value-kind", path)
}

pub(crate) fn wrong_kind_at(path: &Path, member: &str) -> ReadStop {
    defect_below(
        Code::InvalidRuntimeInput,
        "wrong-value-kind",
        path,
        &[member],
    )
}

fn wrong_kind_at2(path: &Path, outer: &str, member: &str) -> ReadStop {
    defect_below(
        Code::InvalidRuntimeInput,
        "wrong-value-kind",
        path,
        &[outer, member],
    )
}

fn invalid_at2(path: &Path, outer: &str, member: &str) -> ReadStop {
    defect_below(
        Code::InvalidRuntimeInput,
        "invalid-value",
        path,
        &[outer, member],
    )
}

fn missing_member_at(path: &Path, outer: &str) -> ReadStop {
    defect_below(Code::InvalidRuntimeInput, "missing-member", path, &[outer])
}

/// `unknown-member` at the first member of `payload` outside `allowed`.
fn unknown_member_at(
    path: &Path,
    outer: &str,
    payload: &Map<String, Json>,
    allowed: &[&str],
) -> ReadStop {
    match payload
        .keys()
        .find(|name| !allowed.contains(&name.as_str()))
    {
        Some(extra) => defect_below(
            Code::InvalidRuntimeInput,
            "unknown-member",
            path,
            &[outer, extra],
        ),
        None => ReadStop::Fault("payload-has-an-unknown-member"),
    }
}

/// The one tag an object that is no native payload carries.
fn tag_of(object: &Map<String, Json>) -> Option<&str> {
    if object.len() == 1 {
        object.keys().next().map(String::as_str)
    } else {
        None
    }
}

/// The payload of `tag` when `object` is exactly `{tag: payload}`: another
/// single tag is `wrong-value-kind`, an extra member `unknown-member`.
fn tagged<'a>(object: &'a Map<String, Json>, tag: &str, path: &Path) -> Result<&'a Json, ReadStop> {
    let Some(payload) = object.get(tag) else {
        return Err(wrong_kind(path));
    };
    if let Some(extra) = object.keys().find(|name| name.as_str() != tag) {
        return Err(defect_below(
            Code::InvalidRuntimeInput,
            "unknown-member",
            path,
            &[extra],
        ));
    }
    Ok(payload)
}

/// A native payload object `{"kind": kind, <members>}`: a `kind` of another
/// form is `wrong-value-kind`, a missing member `missing-member`, an extra
/// one `unknown-member`.
#[ix_trace_rs::string_edge]
fn native(
    object: &Map<String, Json>,
    kind: &str,
    members: &[&str],
    path: &Path,
) -> Result<(), ReadStop> {
    match object.get("kind") {
        Some(Json::String(held)) if held == kind => {}
        _ => return Err(wrong_kind(path)),
    }
    if let Some(missing) = members.iter().find(|member| !object.contains_key(**member)) {
        let _ = missing;
        return Err(defect(Code::InvalidRuntimeInput, "missing-member", path));
    }
    if let Some(extra) = object
        .keys()
        .find(|name| name.as_str() != "kind" && !members.contains(&name.as_str()))
    {
        return Err(defect_below(
            Code::InvalidRuntimeInput,
            "unknown-member",
            path,
            &[extra],
        ));
    }
    Ok(())
}

fn string_member<'a>(
    object: &'a Map<String, Json>,
    member: &str,
    path: &Path,
) -> Result<&'a str, ReadStop> {
    match object.get(member) {
        Some(Json::String(text)) => Ok(text),
        _ => Err(wrong_kind_at(path, member)),
    }
}

fn string_member_of<'a>(
    payload: &'a Map<String, Json>,
    member: &str,
    path: &Path,
    outer: &str,
) -> Result<&'a str, ReadStop> {
    match payload.get(member) {
        Some(Json::String(text)) => Ok(text),
        Some(_) => Err(wrong_kind_at2(path, outer, member)),
        None => Err(missing_member_at(path, outer)),
    }
}

/// The payload of a `variant` form: an object.
fn variant_payload<'a>(
    object: &'a Map<String, Json>,
    path: &Path,
) -> Result<&'a Map<String, Json>, ReadStop> {
    let payload = tagged(object, "variant", path)?;
    payload
        .as_object()
        .ok_or_else(|| wrong_kind_at(path, "variant"))
}

fn expect_empty_object(payload: &Json, path: &Path, tag: &str) -> Result<(), ReadStop> {
    match payload.as_object() {
        Some(object) if object.is_empty() => Ok(()),
        Some(object) => match object.keys().next() {
            Some(extra) => Err(defect_below(
                Code::InvalidRuntimeInput,
                "unknown-member",
                path,
                &[tag, extra],
            )),
            None => Ok(()),
        },
        None => Err(wrong_kind_at(path, tag)),
    }
}

/// An integer payload in FR-038's spelling: a JSON string, an optional
/// leading `-`, no `+`, no leading zero, never `-0`. Another JSON kind is
/// `wrong-value-kind`; a noncanonical spelling is `invalid-value`.
/// The refusal of a Reference or Population argument in a call with no
/// `snapshot` (FR-650 "Arguments").
fn no_snapshot() -> ReadStop {
    ReadStop::Defect(ArgumentDefect {
        code: Code::InvalidRuntimeInput,
        cause: "missing-member",
        path: "/call/snapshot".to_owned(),
        unit_bound: None,
    })
}

/// A Rational object `{"kind": "rational", "numerator", "denominator"}`.
fn rational_object(
    object: &Map<String, Json>,
    path: &Path,
    exec: &Exec,
) -> Result<Rational, ReadStop> {
    native(object, "rational", &["numerator", "denominator"], path)?;
    let numerator = integer_text(&object["numerator"], path, "numerator", exec)?;
    let denominator = integer_text(&object["denominator"], path, "denominator", exec)?;
    if denominator.is_zero() {
        return Err(defect(Code::InvalidRuntimeInput, "invalid-value", path));
    }
    Rational::from_parts(
        &numerator,
        &denominator,
        exec.bounds(),
        exec.storage().budget(),
    )
    .map_err(|stop| read_stop(exec, stop, path))
}

/// A Decimal object `{"kind": "decimal", "coefficient", "scale"}`.
fn decimal_object(
    object: &Map<String, Json>,
    path: &Path,
    exec: &Exec,
) -> Result<Decimal, ReadStop> {
    native(object, "decimal", &["coefficient", "scale"], path)?;
    let coefficient = integer_text(&object["coefficient"], path, "coefficient", exec)?;
    let scale = integer_text(&object["scale"], path, "scale", exec)?
        .to_u64()
        .and_then(|scale| u32::try_from(scale).ok())
        .ok_or_else(|| defect(Code::InvalidRuntimeInput, "invalid-value", path))?;
    Decimal::from_coefficient(coefficient, scale, exec.bounds(), exec.storage().budget())
        .map_err(|stop| read_stop(exec, stop, path))
}

fn integer_text(
    payload: &Json,
    path: &Path,
    member: &str,
    exec: &Exec,
) -> Result<Integer, ReadStop> {
    let Json::String(text) = payload else {
        return Err(wrong_kind_at(path, member));
    };
    // A non-canonical spelling is a semantic stop, which reads as `invalid-value`.
    Integer::parse_canonical(text, exec.bounds(), exec.storage().budget())
        .map_err(|stop| read_stop(exec, stop, path))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn forms() -> Forms<'static> {
        // An empty environment: the types below name no declaration.
        static TYPES: std::sync::OnceLock<TypeEnvironment> = std::sync::OnceLock::new();
        let bounds: &'static filament_exact::Bounds =
            Box::leak(Box::new(crate::route::test_bounds()));
        let storage: &'static filament_exact::StorageBudget = Box::leak(Box::new(
            filament_exact::StorageBudget::new(
                filament_exact::StorageClass::Builder,
                crate::route::DEFAULT_BUILDER_BYTES,
            ),
        ));
        let types = TYPES.get_or_init(|| {
            TypeEnvironment::bounded(
                Vec::new(),
                Vec::new(),
                filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
                bounds,
                storage,
            )
            .expect("the empty environment is valid")
        });
        // A test-only context that lives as long as the forms built over it.
        let exec: &'static Exec<'static> = Box::leak(Box::new(crate::route::route_exec(bounds)));
        Forms::new(types, &[], exec)
    }

    /// FR-650-AC-6: population has a top-level form, but not a nested one.
    #[trace("FR-650-AC-6")]
    #[test]
    fn types_with_no_run_value_form_are_not_encodable() {
        let forms = forms();
        let bounds = crate::route::test_bounds();
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            crate::route::DEFAULT_BUILDER_BYTES,
        );
        // A population is a form only at the top: a collection or option
        // over one has none (a checked package can carry such a type though
        // source cannot).
        assert!(forms.has_form(&ValueType::Population(Some(1))).unwrap());
        let over_population = ValueType::option(ValueType::Population(Some(1)), &bounds, &storage)
            .expect("option descriptor is admitted");
        assert!(!forms.has_form(&over_population).unwrap());
        let sequence = ValueType::collection(
            CollectionType::new(CollectionKind::Sequence, ValueType::Population(Some(1)), None),
            &bounds,
            &storage,
        )
        .expect("collection descriptor is admitted");
        assert!(!forms.has_form(&sequence).unwrap());
        let boolean_option = ValueType::option(ValueType::Boolean, &bounds, &storage)
            .expect("option descriptor is admitted");
        assert!(forms.has_form(&boolean_option).unwrap());
    }

    /// FR-650: run forms write Map entries in normalized run-key form order;
    /// FR-144's mathematical order belongs to semantic traversal.
    #[trace("FR-650-AC-11", "FR-144-AC-6")]
    #[test]
    fn maps_write_entries_in_run_form_order() {
        let forms = forms();
        let bounds = crate::route::test_bounds();
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            crate::route::DEFAULT_BUILDER_BYTES,
        );
        let map = ValueType::map(
            filament_exact::MapType::new(ValueType::Integer, ValueType::Boolean, None)
                .expect("a leaf key"),
            &bounds,
            &storage,
        )
        .expect("map descriptor is admitted");
        assert!(forms.has_form(&map).unwrap());
        let form = serde_json::json!({
            "map": [
                {"key": {"integer": "10"}, "value": {"boolean": true}},
                {"key": {"integer": "9"}, "value": {"boolean": false}},
            ]
        });
        let value = forms.read(&form, &map).expect("the map form is valid");
        assert_eq!(
            forms.write(&value).expect("the map value is writable"),
            serde_json::json!({
                "map": [
                    {"key": {"integer": "10"}, "value": {"boolean": true}},
                    {"key": {"integer": "9"}, "value": {"boolean": false}},
                ]
            })
        );
    }

    /// FR-650: a set orders its elements by the form with every Decimal
    /// normalized, and writes each element as it is.
    #[trace("FR-650-AC-1")]
    #[test]
    fn a_set_of_decimals_orders_by_the_normalized_form() {
        let forms = forms();
        let bounds = crate::route::test_bounds();
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            crate::route::DEFAULT_BUILDER_BYTES,
        );
        let decimal = filament_exact::DecimalType::from_bounds(
            Integer::from(0_i64),
            Integer::from(1000_i64),
            0,
            2,
            filament_exact::RoundingMode::Exact,
            &bounds,
            &storage,
        )
        .expect("decimal admission stops")
        .expect("a decimal type");
        let collection =
            CollectionType::new(CollectionKind::Set, ValueType::Decimal(decimal), None);
        let ten = Value::Decimal(
            Decimal::from_coefficient(Integer::from(10_i64), 0, &bounds, &storage)
                .expect("ten fits"),
        );
        let one = Value::Decimal(
            Decimal::from_coefficient(Integer::from(100_i64), 2, &bounds, &storage)
                .expect("one fits"),
        );
        let set = match filament_exact::form_collection(&collection, vec![ten, one], &bounds, &storage)
        {
            filament_exact::Outcome::Completed(set) => set,
            filament_exact::Outcome::Stopped(stop) => panic!("set admission stopped: {stop:?}"),
        };
        assert_eq!(
            forms.write(&set).expect("a set of decimals writes"),
            json!({"set": [
                {"kind": "decimal", "coefficient": "100", "scale": "2"},
                {"kind": "decimal", "coefficient": "10", "scale": "0"},
            ]})
        );
    }

    /// FR-356-AC-5: a value nested 100,000 deep is written, its type checked
    /// for a form, and its form normalized on a 512 KiB stack.
    #[trace("FR-356-AC-5")]
    #[test]
    fn deep_value_writes_and_normalizes_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let forms = forms();
                let bounds = crate::route::test_bounds();
                let storage = filament_exact::StorageBudget::new(
                    filament_exact::StorageClass::Builder,
                    crate::route::DEFAULT_BUILDER_BYTES,
                );
                let mut value_type = ValueType::Boolean;
                let mut form = serde_json::json!({"boolean": true});
                for _ in 0..100_000 {
                    value_type = ValueType::option(value_type, &bounds, &storage)
                        .expect("option descriptor is admitted");
                    form = serde_json::json!({"present": form});
                }
                assert!(forms.has_form(&value_type).unwrap());
                let value = forms.read(&form, &value_type).expect("deep form reads");
                let mut form = forms.write(&value).expect("the deep value is writable");
                normalize_decimals(&mut form, &bounds).expect("normalization is bounded");
                assert!(order_key(&form, &bounds)
                    .expect("ordering is bounded")
                    .len()
                    > 100_000);
                fsl_foundation::node_wire::discard_node_json(form);
            })
            .expect("the thread starts")
            .join()
            .expect("the walks do not overflow the stack");
    }
}
