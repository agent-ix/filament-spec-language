// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-094: model-owned nodes, the `Reference<T>` and
//! `Population<T>[N]` type nodes, clause-function owners and quantity type
//! nodes.
//!
//! A model declaration node stands for one domain package declaration. It
//! is identified by its admitted structural `NodeKey`. A `Reference<T>`
//! carries `T` as an `EffectiveId` (ADR-013 O-05);
//! `check` maps it to its `DeclarationKey` through the admitted effective
//! view's `type_identities` (FR-094-CON-2). Each model
//! declaration node `check` keys is one model correspondence entry, and
//! `check` is the correspondence's only writer.

use filament_checked::model::timed::{ClockCollectionShape, ClockPlaceStep};
use filament_checked::node::{AuthoredBound, EndSide};
use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{
    BoundedQuantityType, CarriedQuantityType, EffectiveId, Integer, NodeKey, QuantityCarrier, Stop,
    UnitDomain, UnitId, ValueType,
};

use crate::check::exact_ops::Exact;

use super::{
    generated_location, identifiers, refuse, require_admitted, type_declaration, Lowering,
    NodeContent,
};
use crate::check::assemble::DimensionEquivalence;
use crate::check::family::OccurrenceRole;
use crate::check::refusal::internal::semantic_key as fault;
use crate::value::node_path;

use crate::check::node_key::{
    Binding, BindingValue, BodyTerm, GroupMember, GroupTerm, LeafTerm, MemberTerm, ModelOwner,
    NodeRef, NodeTag, Owner,
};
use crate::check::refusal::{CheckCause, KeyFault, SemanticCheckRefusal};
use crate::model::clock_reference::PlaceRow;
use crate::model::domain_package::{
    DomainPackage, DomainPackageRecord, NativeValueType, PopulationRecord, RelationshipRecord,
    ValueTypeRef,
};
use crate::model::key::{model_declaration_key, record_form, record_node_key};
use crate::model::normalize::EffectiveView;
use crate::model::variant_declaration::VariantTypeDeclaration;
use crate::value::nominal_payload::{
    DimensionEquivalencePayload, DimensionPayload, NominalPayload, UnitPayload,
};
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::population::PopulationDomain;
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::quantity::QuantityUnit;
use filament_semantic_value::unit::{NominalDeclaration, NominalUnitForm};
use fsl_forms::{DeclaredClauseKind, NameForm};
use fsl_foundation::walk::{fold, Entered, Flow, Fold, Kids};
use fsl_semantics_model::model::state::ModelDeclarationTable;
use ix_trace_rs::implements;

/// One clock place of an object type of the package (FR-230 "Places",
/// FSpec FR-415 "Clock places").
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PackagePlace {
    /// The object type whose field holds the place.
    pub(crate) owner: EffectiveId,
    /// The object's field the place is under: the member an operation's
    /// frame names to reset it.
    pub(crate) field: DeclarationKey,
    /// The path from the object to the clock, the object's field first.
    pub(crate) path: Vec<ClockPlaceStep>,
    /// Whether an optional member (`presence: optional`, `Option<Clock>`)
    /// is on the path.
    pub(crate) optional: bool,
    /// Whether the optional member is the clock's own and no other is on
    /// the path: an `Option<Clock>`, whose presence is a bit (FR-230
    /// "Presence bit").
    pub(crate) bit: bool,
    /// Whether the place is a union case's payload directly under the
    /// object's field, guarded by the case (FR-230 "Records, tuples and
    /// unions"), with no other guard on its path.
    pub(crate) case: bool,
    /// The clock aliases the member holding the clock is typed by, directly
    /// or as a sequence's items, each alias of an alias on the chain.
    pub(crate) aliases: Vec<DeclarationKey>,
    /// The identity of the object type declaring the place's field: the
    /// declaring type of the first resolved row.
    pub(crate) declaring: String,
    /// For each path step, the declared member type it reaches, rendered
    /// (`Sequence<ix://p/Timer>`, `Option<ix://filament/native/Clock>`), and
    /// the member identity of a field step (FSpec FR-322 "Timed-model
    /// nodes", `resolved_path`).
    pub(crate) members: Vec<(String, Option<String>)>,
    /// Element identities supplied by checked types for source collection slots.
    pub(crate) resolved_slots: BTreeMap<usize, String>,
    /// Whether the place is a source timed model's, whose tuple and union
    /// member identities FSpec FR-789 spells `<type>/p<i>` and `<type>/<case>`.
    pub(crate) source: bool,
}

/// One clock member of a source record, tuple or union payload, as FSpec
/// FR-367 "Member entries" writes it: the FSpec FR-789 rendering of its type
/// and its collection layers, outermost first.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceClockEntry {
    /// The rendered type, as the member's `resolved_path` row spells it.
    pub member_type: String,
    /// Whether the member is optional.
    pub optional: bool,
    /// Each collection layer's kind, minimum and maximum (`unbounded` with
    /// none).
    pub collections: Vec<(String, String, String)>,
}

/// The authored members of a source record, tuple or union that holds a
/// clock directly, in declaration order: `None` for a data member, which has
/// a node, and the clock entry for a clock member, which has none.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SourceClockMembers {
    /// A record's fields, each by name.
    Record(Vec<(String, Option<SourceClockEntry>)>),
    /// A tuple's positions.
    Tuple(Vec<Option<SourceClockEntry>>),
    /// A union's members, each by name with its payload positions.
    Union(Vec<(String, Vec<Option<SourceClockEntry>>)>),
}

/// A source value type's clock paths and its FR-322 type identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SourceClockLayout {
    pub identity: String,
    pub places: Vec<SourceClockPlace>,
    /// The authored members when the type holds a clock directly.
    pub members: Option<SourceClockMembers>,
}

/// A clock component's path within a source-declared checked value type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SourceClockPlace {
    /// Steps below the value's containing field.
    pub path: Vec<ClockPlaceStep>,
    /// Whether the path passes through an optional value or case.
    pub optional: bool,
    /// Whether this clock alone introduces an optional presence bit.
    pub bit: bool,
    /// Whether this clock is directly guarded by its union case.
    pub case: bool,
    /// Resolved member rows corresponding to the steps.
    pub members: Vec<(String, Option<String>)>,
    pub slots: BTreeMap<usize, String>,
}

/// The wire name of a collection of `shape` (FSpec FR-322 `slot` step).
pub fn collection_kind(shape: ClockCollectionShape) -> &'static str {
    if shape.is_map() {
        return "map";
    }
    match (shape.ordered(), shape.unique()) {
        (true, false) => "sequence",
        (false, true) => "set",
        (false, false) => "bag",
        (true, true) => "ordered_set",
    }
}

/// `inner` wrapped in the collection type of `shape`.
fn collection_type(shape: ClockCollectionShape, inner: &str) -> String {
    let kind = match (shape.ordered(), shape.unique()) {
        (true, false) => "Sequence",
        (false, true) => "Set",
        (false, false) => "Bag",
        (true, true) => "OrderedSet",
    };
    format!("{kind}<{inner}>")
}

/// FR-322 identities on clock-bearing value paths. Scalar data cannot hold
/// a clock; nominal data, options, collections and map values can.
pub(crate) fn clock_type_identity(
    value_type: &ValueType,
    nominal: impl Fn(&NodeKey) -> Option<String>,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<Option<String>, filament_exact::Stop> {
    enum Part<'a> {
        Value(&'a ValueType),
        Text(&'static str),
    }
    let mut pending = vec![Part::Value(value_type)];
    let mut output = String::new();
    while let Some(part) = pending.pop() {
        let value_type = match part {
            Part::Text(text) => {
                output.push_str(text);
                continue;
            }
            Part::Value(value_type) => value_type,
        };
        match value_type {
            ValueType::Composite(key) => match nominal(key) {
                Some(name) => output.push_str(&name),
                None => output.push_str(&exact.key_text(key)?),
            },
            ValueType::Option(inner) => {
                output.push_str("Option<");
                pending.push(Part::Text(">"));
                pending.push(Part::Value(inner));
            }
            ValueType::Collection(collection) => {
                output.push_str(match collection.kind() {
                    filament_exact::CollectionKind::Sequence => "Sequence<",
                    filament_exact::CollectionKind::Set => "Set<",
                    filament_exact::CollectionKind::Bag => "Bag<",
                    filament_exact::CollectionKind::OrderedSet => "OrderedSet<",
                });
                pending.push(Part::Text(">"));
                pending.push(Part::Value(collection.element()));
            }
            ValueType::Map(map) => {
                output.push_str("Map<");
                pending.push(Part::Text(">"));
                pending.push(Part::Value(map.values()));
                pending.push(Part::Text(", "));
                // FSpec FR-789 "Rendering": a native scalar key renders as its bare
                // name, as the reader's `key_rendering` spells it.
                match map.key() {
                    ValueType::String => pending.push(Part::Text("Text")),
                    ValueType::Boolean => pending.push(Part::Text("Boolean")),
                    ValueType::Integer => pending.push(Part::Text("Integer")),
                    ValueType::Uuid => pending.push(Part::Text("UUID")),
                    ValueType::Timestamp => pending.push(Part::Text("Timestamp")),
                    ValueType::Bytes => pending.push(Part::Text("Bytes")),
                    key => pending.push(Part::Value(key)),
                }
            }
            ValueType::Boolean => output.push_str("ix://filament/native/Boolean"),
            ValueType::Integer => output.push_str("ix://filament/native/Integer"),
            ValueType::String => output.push_str("ix://filament/native/String"),
            ValueType::Uuid => output.push_str("ix://filament/native/UUID"),
            ValueType::Timestamp => output.push_str("ix://filament/native/Timestamp"),
            _ => return Ok(None),
        }
    }
    Ok(Some(output))
}

/// The element type of the rendered collection type `rendered`, read
/// through an `Option<..>` around it (FSL FR-230-AC-19's `o:
/// Option<Sequence<Clock>[0, 2]>`). A string edge: `rendered` is the
/// `resolved_path` row text this module renders.
#[ix_trace_rs::string_edge]
fn element_type(rendered: &str) -> &str {
    let rendered = rendered
        .strip_prefix("Option<")
        .and_then(|inner| inner.strip_suffix('>'))
        .unwrap_or(rendered);
    ["Sequence<", "Set<", "Bag<", "OrderedSet<"]
        .iter()
        .find_map(|prefix| rendered.strip_prefix(prefix)?.strip_suffix('>'))
        .unwrap_or(rendered)
}

/// The rendered type of the member `field` whose held type renders as
/// `declared`: the collection or `Option` around it. An optional collection
/// member holds optional elements: `q: Sequence<Option<Clock>>[0, 2]` (FSpec
/// FR-322's timed-slot-selector vectors, the presence place `q`). The one
/// renderer of a source member's type: the clock places and a source
/// object's clock entry both use it.
fn field_member_type(
    field: &crate::model::domain_package::FieldMemberRecord,
    declared: String,
) -> String {
    let optional = matches!(field.presence, filament_exact::Presence::Optional);
    let element = if optional {
        format!("Option<{declared}>")
    } else {
        declared
    };
    if single(field) {
        return element;
    }
    collection_type(
        filament_checked::construct::clock_collection_shape(
            field.multiplicity.ordered,
            field.multiplicity.unique,
            field.multiplicity.lower,
            field.multiplicity.upper,
            false,
        ),
        &element,
    )
}

/// The rendered type of a source object field typed `Clock` (FR-569-AC-17).
pub fn clock_field_member_type(field: &crate::model::domain_package::FieldMemberRecord) -> String {
    field_member_type(field, "ix://filament/native/Clock".to_owned())
}

/// The declared name of a scalar map key. Unsupported references return
/// `None` so a clock-place path is omitted instead of borrowing the map type's
/// identity as its key rendering.
fn rendered_map_key_name(
    records: &BTreeMap<DeclarationKey, DomainPackageRecord>,
    value_type: &ValueTypeRef,
) -> Option<String> {
    match value_type {
        ValueTypeRef::Native(native) => Some(native.as_str().to_owned()),
        ValueTypeRef::Package(key) => match records.get(key) {
            Some(
                DomainPackageRecord::AliasType(_)
                | DomainPackageRecord::ScalarType(_)
                | DomainPackageRecord::Enum(_),
            ) => Some(key.node.clone()),
            _ => None,
        },
        ValueTypeRef::Unit(name) => Some(name.clone()),
        ValueTypeRef::Clock | ValueTypeRef::Resolved(_) => None,
    }
}

/// Test-only: the production walk writes the same text in one pass.
#[cfg(test)]
fn rendered_map_type(
    records: &BTreeMap<DeclarationKey, DomainPackageRecord>,
    key_type: &ValueTypeRef,
    value_type: &str,
) -> Option<String> {
    Some(format!(
        "Map<{}, {value_type}>",
        rendered_map_key_name(records, key_type)?
    ))
}

/// Whether `field` holds one value: multiplicity `[1, 1]`, not a collection.
fn single(field: &crate::model::domain_package::FieldMemberRecord) -> bool {
    field.multiplicity.lower == 1 && field.multiplicity.upper == Some(1)
}

/// Whether the place path `place` lies strictly below `path`: the value at
/// `path` holds the place.
pub(crate) fn strictly_below(place: &[ClockPlaceStep], path: &[ClockPlaceStep]) -> bool {
    place.len() > path.len() && place.starts_with(path)
}

impl PackagePlace {
    /// The place's `resolved_path` rows, one for each path step (FSpec
    /// FR-322 "Timed-model nodes").
    pub(crate) fn rows(&self) -> Vec<PlaceRow> {
        let mut rows: Vec<PlaceRow> = Vec::with_capacity(self.path.len());
        for (index, step) in self.path.iter().enumerate() {
            let previous = rows.last().map(|row| row.member_type.clone());
            let (member_type, identity) = self.members.get(index).cloned().unwrap_or_default();
            let (declaring_type, member_identity) = match step {
                ClockPlaceStep::Field(name) => {
                    let declaring = previous.unwrap_or_else(|| self.declaring.clone());
                    let identity = name
                        .parse::<u64>()
                        .ok()
                        .map(|position| {
                            if self.source {
                                format!("{declaring}/p{position}")
                            } else {
                                format!("{declaring}/tuple/{position}")
                            }
                        })
                        .or(identity)
                        .unwrap_or_default();
                    (declaring, identity)
                }
                ClockPlaceStep::Slot(shape) if shape.is_map() => {
                    let parent = previous.unwrap_or_default();
                    (parent.clone(), format!("{parent}[slot]"))
                }
                ClockPlaceStep::Slot(_) => {
                    let parent = previous.unwrap_or_default();
                    (
                        self.resolved_slots
                            .get(&index)
                            .cloned()
                            .unwrap_or_else(|| element_type(&parent).to_owned()),
                        format!("{parent}[slot]"),
                    )
                }
                ClockPlaceStep::Union(case) => {
                    let declaring = previous.unwrap_or_default();
                    let identity = identity.unwrap_or_else(|| {
                        if self.source {
                            format!("{declaring}/{case}")
                        } else {
                            format!("{declaring}/union/{case}")
                        }
                    });
                    (declaring, identity)
                }
            };
            let (collection_kind, minimum, maximum) = match self.path.get(index + 1) {
                Some(ClockPlaceStep::Slot(shape)) => (
                    collection_kind(*shape).to_owned(),
                    (*shape).min().to_string(),
                    (*shape)
                        .max()
                        .map_or_else(|| "unbounded".to_owned(), |max| max.to_string()),
                ),
                _ => ("none".to_owned(), String::new(), String::new()),
            };
            rows.push(PlaceRow {
                declaring_type,
                member_identity,
                member_type,
                collection_kind,
                minimum,
                maximum,
            });
        }
        rows
    }

    /// The place's path written with `.` between its steps.
    pub(crate) fn name(&self) -> String {
        self.path
            .iter()
            .map(|step| match step {
                ClockPlaceStep::Field(name) | ClockPlaceStep::Union(name) => name.as_str(),
                ClockPlaceStep::Slot(shape) if shape.is_map() => "[key]",
                ClockPlaceStep::Slot(_) => "[slot]",
            })
            .collect::<Vec<_>>()
            .join(".")
    }
}

/// One admitted domain package, as `check` keys its declarations (FR-094
/// "Inputs"): its model selection, its records by declaration key, and
/// its effective view's `type_identities`, read from `EffectiveId` to
/// `DeclarationKey`; and the alias of the `model` declaration that selects
/// it, when one does.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmittedModel {
    alias: Option<String>,
    /// The unit that declares this model, for a source model: its types and
    /// populations are visible in that unit only.
    source_unit: Option<fsl_foundation::source::provenance::RawSourceRef>,
    /// The name of the checked package this source model belongs to, which its
    /// object types' node keys are minted under.
    source_package: Option<String>,
    declarations: ModelDeclarationTable,
    /// FCD dimensions and units retained for FR-230's owner-qualified graph.
    pub(crate) dimensions: Vec<crate::model::domain_package::PackageDimensionRecord>,
    pub(crate) units: Vec<crate::model::domain_package::PackageUnitRecord>,
    index: std::sync::Arc<crate::model::index::ModelIndex>,
    /// The systems kind mapping, computed once under the same limits as the
    /// effective view when the model is assembled. Protocol relationship
    /// references reuse this admitted projection instead of rescanning the
    /// whole package. `None` when the classification exceeds those limits.
    systems: Option<crate::model::systems::SystemsClassification>,
    /// The limits under which the package's effective view was normalized.
    normalization_limits: crate::model::accounting::ModelNormalizationLimits,
    /// Each type's direct supertypes, from the inherit facts of its effective
    /// declaration; ancestry beyond one edge is followed on demand.
    supertypes: BTreeMap<DeclarationKey, Vec<DeclarationKey>>,
    /// The authored bound (FR-380) of each population this package's
    /// `bound` declarations name, by the population's declaration key.
    /// Empty until the assembler resolves the unit's bounds.
    population_bounds: BTreeMap<DeclarationKey, AuthoredBound>,
    /// Every clock place of the package's object types
    /// ([`Self::clock_places`]), found once from `records`.
    places: Vec<PackagePlace>,
    source_places: BTreeMap<NodeKey, SourceClockLayout>,
    source_field_spans: BTreeMap<DeclarationKey, fsl_foundation::Span>,
    /// Each field's declared position, by `(owner, field name)`, found once
    /// from `records`.
    field_positions: BTreeMap<(DeclarationKey, String), usize>,
    /// Every required single-valued field whose type is a package object
    /// type, `(owner, field name, target)`: [`Self::referenced_object`],
    /// found once from `records`.
    references: Vec<(EffectiveId, String, EffectiveId)>,
}

/// The kind of model declaration that declares an operation member.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeclaringForm {
    /// An object type with no interface features.
    ObjectType,
    /// An object type that is a systems interface.
    SystemsInterface,
    /// A state machine.
    StateMachine,
    /// A process.
    Process,
}

/// The selected model facts needed to join one lowered operation anchor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedOperationMember {
    /// The selected domain document identity.
    pub selected_document: Box<str>,
    /// The closed form of the declaring model declaration.
    pub declaring_form: DeclaringForm,
    /// The original IR identity of the declaring model node.
    pub original_model_identity: Box<str>,
    /// The original IR identity of the operation member.
    pub original_operation_identity: Box<str>,
    /// The declaring effective type the model stage selected.
    pub declaring: EffectiveId,
    /// The operation's name in that declaration, which with `declaring`
    /// identifies the checked operation.
    pub operation: Box<str>,
}

/// Selected model declaration facts retained for one lowered enum node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedModelEnumDeclaration {
    /// The selected domain document identity.
    pub selected_document: Box<str>,
    /// The original enum declaration identity in that document.
    pub original_identity: Box<str>,
    /// The checker's canonical shape of the variant type: its cases'
    /// variants in canonical order (never derived from a node key).
    pub shape: filament_exact::EnumShape,
}

/// How one case of a selected model union carries its payload.
#[derive(Debug, Eq, PartialEq)]
#[allow(clippy::large_enum_variant)] // a boxed ValueType would bypass the storage budget
pub enum SelectedModelUnionPayload {
    /// A nullary case.
    None,
    /// A `Clock` payload: a clock place, never a data position.
    Clock,
    /// A data payload: its lowered type node and its original value type.
    Data {
        /// The lowered node of the payload type.
        node: NodeKey,
        /// The payload type as the checked type environment holds it.
        original_type: ValueType,
    },
}

/// One case of a [`SelectedModelUnion`].
#[derive(Debug, Eq, PartialEq)]
pub struct SelectedModelUnionCase {
    /// The case name.
    pub name: Box<str>,
    /// The case's authored index among the selected document's variants.
    pub position: usize,
    /// The original case identity in the selected document.
    pub original_identity: Box<str>,
    /// How the case carries its payload.
    pub payload: SelectedModelUnionPayload,
}

/// Selected model facts retained for one lowered payload-bearing variant type
/// (a union): its document and its cases in canonical (case-name byte) order.
#[derive(Debug, Eq, PartialEq)]
pub struct SelectedModelUnion {
    /// The selected domain document identity.
    pub selected_document: Box<str>,
    /// The cases, in ascending UTF-8 byte order of name.
    pub cases: Vec<SelectedModelUnionCase>,
}

impl SelectedModelUnion {
    /// This union's facts copied under `bounds` and `storage`.
    pub(crate) fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let mut cases = Vec::new();
        cases.try_reserve_exact(self.cases.len()).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: self
                    .cases
                    .len()
                    .saturating_mul(std::mem::size_of::<SelectedModelUnionCase>()),
            })
        })?;
        for case in &self.cases {
            cases.push(SelectedModelUnionCase {
                name: case.name.clone(),
                position: case.position,
                original_identity: case.original_identity.clone(),
                payload: match &case.payload {
                    SelectedModelUnionPayload::None => SelectedModelUnionPayload::None,
                    SelectedModelUnionPayload::Clock => SelectedModelUnionPayload::Clock,
                    SelectedModelUnionPayload::Data {
                        node,
                        original_type,
                    } => SelectedModelUnionPayload::Data {
                        node: node.clone(),
                        original_type: original_type.checked_copy(bounds, storage)?,
                    },
                },
            });
        }
        Ok(Self {
            selected_document: self.selected_document.clone(),
            cases,
        })
    }
}

/// Selected model member facts retained for one lowered enum case node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedModelEnumMember {
    /// The enum declaration's admitted FSL node key.
    pub declaration_key: NodeKey,
    /// The selected domain document identity.
    pub selected_document: Box<str>,
    /// The original enum declaration identity in that document.
    pub enum_original_identity: Box<str>,
    /// The original member identity in that document.
    pub member_original_identity: Box<str>,
    /// The selected case label.
    pub case: Box<str>,
    /// The checker's variant at this case's canonical rank in the shape.
    pub variant: filament_exact::VariantId,
}

/// One population of an admitted package as FR-391 names it
/// ([`AdmittedModel::named_populations`]).
pub(crate) struct NamedPopulationRecord<'m> {
    /// The population's name past the package identity, `P` of `M::P`.
    pub(crate) name: &'m str,
    /// The population's declaration.
    pub(crate) key: &'m DeclarationKey,
    /// Its ordinal among the package's populations.
    pub(crate) ordinal: usize,
    /// Its canonical member type.
    pub(crate) canonical: EffectiveId,
    /// Its declared member types the package admits.
    pub(crate) members: Vec<EffectiveId>,
    /// The unit's authored bound on it.
    pub(crate) bound: Option<&'m AuthoredBound>,
}

/// The `Origin::TypeDeclaration` name the `[N]` of the `bound` declaration
/// labelled `label` is located under. Spaced, so it names no declared type.
pub(crate) fn bound_origin(label: &str) -> String {
    format!("bound {label}")
}

/// The `Origin::TypeDeclaration` name the declaration of the dimension or
/// unit `name` is located under (FR-091-AC-44: dimensions, units and types
/// are namespaces of their own). Spaced, so it names no declared type. The
/// position is namespaced, the node's `declaration` name is not: a unit and
/// a record of one name emit a package the strict reader refuses
/// (Remaining work: QSL-950).
pub(crate) fn quantity_origin(kind: QuantityKind, name: &str) -> String {
    match kind {
        QuantityKind::Dimension => format!("dimension {name}"),
        QuantityKind::Unit => format!("unit {name}"),
    }
}

/// Which quantity declaration namespace a [`quantity_origin`] names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum QuantityKind {
    /// A `dimension` declaration.
    Dimension,
    /// A `unit` declaration.
    Unit,
}

/// One lineage's parent member, as the staged admission selects it.
pub(crate) struct ParentSlot<T> {
    /// The member's identity in the staged admission.
    pub(crate) field: filament_semantic_value::declaration::FieldRef,
    /// Its record, when a record declares it.
    pub(crate) key: Option<DeclarationKey>,
    /// What the caller keeps of its declared value type.
    pub(crate) value_type: T,
    /// Its declared presence.
    pub(crate) presence: filament_exact::Presence,
}

/// Why a parent slot could not be read.
pub(crate) enum ParentSlotFailure {
    /// A conformance walk reached its ancestor-edge ceiling.
    Incomplete(crate::model::accounting::NormalizationStepLimit),
    /// The staged admission refused the read.
    Pending(filament_semantic_value::declaration::PendingFieldFailure),
    /// Keeping a parent's declared type stopped under the bounds.
    Stopped(Stop),
}

impl From<Stop> for ParentSlotFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<crate::model::accounting::NormalizationStepLimit> for ParentSlotFailure {
    fn from(incomplete: crate::model::accounting::NormalizationStepLimit) -> Self {
        Self::Incomplete(incomplete)
    }
}

impl From<filament_semantic_value::declaration::PendingFieldFailure> for ParentSlotFailure {
    fn from(failure: filament_semantic_value::declaration::PendingFieldFailure) -> Self {
        Self::Pending(failure)
    }
}

/// Why an [`AdmittedModel`] cannot be formed: the effective view was
/// normalized under another model selection than the domain package's.
/// Both selections are boxed, keeping the error small.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("the effective view's model selection {view:?} is not the domain package's {package:?}")]
pub struct ForeignView {
    /// The domain package's own selection.
    pub package: Box<DomainPackageRef>,
    /// The view's selection.
    pub view: Box<DomainPackageRef>,
}

/// Why [`AdmittedModel::new`] admits no model: the view is another
/// package's, or finding the clock places stopped under the bounds.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ModelAdmissionFailure {
    /// The view is not the package's own.
    #[error(transparent)]
    Foreign(#[from] ForeignView),
    /// Finding the clock places stopped under the bounds.
    #[error("finding the model's clock places stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Stop> for ModelAdmissionFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl AdmittedModel {
    /// The package's records where it declares a unit bound.
    pub(crate) fn records_with_unit_bounds(&self) -> Option<Vec<DomainPackageRecord>> {
        self.declarations
            .records
            .values()
            .any(|record| matches!(record, DomainPackageRecord::ValueBound(_)))
            .then(|| self.declarations.records.values().cloned().collect())
    }

    /// The selected model's Port roles, each keyed by its package identity
    /// and source artifact, with its declaration key and owning effective
    /// object type.
    pub(crate) fn port_roles(
        &self,
    ) -> impl Iterator<Item = ((String, String), (DeclarationKey, EffectiveId))> + '_ {
        self.declarations.records.values().filter_map(|record| {
            let DomainPackageRecord::Endpoint(port) = record else {
                return None;
            };
            let artifact =
                crate::model::intake::type_identity_segment(&port.key.package, &port.key.node)?;
            let DomainPackageRecord::Component(part) =
                self.declarations.records.get(&port.owning_component)?
            else {
                return None;
            };
            let owner = self.object_type_id(&part.owning_type)?;
            Some((
                (
                    self.declarations.selection.identity.clone(),
                    artifact.to_owned(),
                ),
                (port.key.clone(), owner),
            ))
        })
    }

    /// Check a systems Connection, retaining its substantive failures and ceilings.
    /// `None` means the declaration does not classify as a Connection.
    pub(crate) fn connection_admission(
        &self,
        key: &DeclarationKey,
        cancel: &filament_exact::Cancel,
    ) -> Option<crate::model::systems::ConnectionCheckOutcome> {
        use crate::model::accounting::NormalizationSteps;
        use crate::model::systems::{check_connection, Kind};
        let systems = self.systems.as_ref()?;
        if systems.actual_kind(key) != Kind::Connection {
            return None;
        }
        let mut meter =
            NormalizationSteps::new(self.normalization_limits).with_cancel(cancel.clone());
        Some(check_connection(&self.index, systems, key, &mut meter))
    }

    /// Resolve the effective object types owning a Connection's two Ports.
    /// The caller checks admission separately to retain failures and ceilings.
    pub(crate) fn connection_ends(&self, key: &DeclarationKey) -> Option<[ValueType; 2]> {
        if self.systems.as_ref()?.actual_kind(key) != crate::model::systems::Kind::Connection {
            return None;
        }
        let DomainPackageRecord::Relationship(relationship) = self.declarations.records.get(key)?
        else {
            return None;
        };
        let endpoint_owner = |endpoint: &DeclarationKey| {
            let DomainPackageRecord::Endpoint(port) = self.declarations.records.get(endpoint)?
            else {
                return None;
            };
            let DomainPackageRecord::Component(part) =
                self.declarations.records.get(&port.owning_component)?
            else {
                return None;
            };
            self.object_type_id(&part.owning_type)
        };
        Some([
            ValueType::Reference(endpoint_owner(&relationship.source.type_identity)?),
            ValueType::Reference(endpoint_owner(&relationship.target.type_identity)?),
        ])
    }

    /// Each directly declared object, process or state-machine operation and
    /// the exact record of its owner. Persistence-interface and
    /// systems-interface operations are not FR-496 frame declarations. The
    /// identity parser is the model intake parser used for every member
    /// lookup; it does not select a declaration by ordering or display text.
    pub(crate) fn operation_effect_inputs(
        &self,
    ) -> impl Iterator<
        Item = (
            &DomainPackageRecord,
            &crate::model::domain_package::OperationMemberRecord,
        ),
    > {
        self.declarations.records.values().filter_map(|record| {
            let DomainPackageRecord::OperationMember(operation) = record else {
                return None;
            };
            let owner = self.declarations.records.get(&operation.owner)?;
            let included = matches!(
                owner,
                DomainPackageRecord::ObjectType(object) if object.interface_features.is_none()
            ) || matches!(
                owner,
                DomainPackageRecord::Process(_) | DomainPackageRecord::StateMachine(_)
            );
            included.then_some((owner, operation))
        })
    }

    /// The declarations FR-496's rows name, which FR-094 roots: each
    /// operation's declaring owner and the subjects of its frame, a written
    /// field by its declaring node. Read from the admitted records alone, so
    /// the set does not depend on whether the carrier can be formed
    /// (FR-496-AC-5).
    pub(crate) fn operation_effect_declarations(
        &self,
        exact: Exact<'_>,
    ) -> Result<Vec<&DeclarationKey>, Stop> {
        let mut declarations = Vec::new();
        for declaration in self
            .operation_effect_inputs()
            .flat_map(move |(_, operation)| {
                let effect = &operation.effect;
                let written = effect.written_fields().filter_map(move |member| {
                    match self.declarations.records.get(member)? {
                        DomainPackageRecord::FieldMember(field) => Some(&field.owner),
                        DomainPackageRecord::Relationship(_) => Some(member),
                        _ => None,
                    }
                });
                std::iter::once(&operation.owner)
                    .chain(written)
                    .chain(&effect.creates)
                    .chain(&effect.deletes)
            })
        {
            if self.model_node_key(declaration, exact)?.is_some() {
                declarations.push(declaration);
            }
        }
        Ok(declarations)
    }

    /// The declared member name carried by the selected source identity.
    pub(crate) fn original_member_name<'a>(&self, key: &'a DeclarationKey) -> Option<&'a str> {
        let owner = self
            .declarations
            .records
            .get(key)
            .and_then(|record| match record {
                DomainPackageRecord::OperationMember(operation) => Some(&operation.owner),
                DomainPackageRecord::FieldMember(field) => Some(&field.owner),
                _ => None,
            })?;
        crate::model::intake::member_identity_name(&owner.node, &key.node)
    }

    /// The selected document identity for this admitted model.
    pub(crate) fn selected_document(&self) -> &str {
        self.declarations.selection.identity.as_str()
    }

    /// A selected declaration record by its original key.
    pub(crate) fn declaration_record(&self, key: &DeclarationKey) -> Option<&DomainPackageRecord> {
        self.declarations.records.get(key)
    }

    /// The original FCD identity of `case` under the selected enum record.
    pub(crate) fn variant_member_original_identity(
        &self,
        declaration: &DeclarationKey,
        case: &str,
    ) -> Option<&str> {
        matches!(
            self.declarations.records.get(declaration),
            Some(DomainPackageRecord::Enum(_))
        )
        .then_some(())?;
        self.declarations
            .records
            .values()
            .find_map(|record| match record {
                DomainPackageRecord::Variant(variant)
                    if &variant.owner == declaration && variant.case == case =>
                {
                    Some(variant.key.node.as_str())
                }
                _ => None,
            })
    }

    pub(crate) fn selected_operation_member(
        &self,
        operation: &filament_checked::model::operation::ClauseOperation,
    ) -> Option<SelectedOperationMember> {
        let operation_key = self.operation_key(operation)?;
        let DomainPackageRecord::OperationMember(_) =
            self.declarations.records.get(operation_key)?
        else {
            return None;
        };
        let declaring_key = self.declarations.types.get(operation.declaring())?;
        let declaring_form = match self.declarations.records.get(declaring_key)? {
            DomainPackageRecord::ObjectType(object) if object.interface_features.is_some() => {
                DeclaringForm::SystemsInterface
            }
            DomainPackageRecord::ObjectType(_) => DeclaringForm::ObjectType,
            DomainPackageRecord::StateMachine(_) => DeclaringForm::StateMachine,
            DomainPackageRecord::Process(_) => DeclaringForm::Process,
            _ => return None,
        };
        Some(SelectedOperationMember {
            selected_document: self.declarations.selection.identity.as_str().into(),
            declaring_form,
            original_model_identity: declaring_key.node.as_str().into(),
            original_operation_identity: operation_key.node.as_str().into(),
            declaring: operation.declaring().clone(),
            operation: operation.declaration().name().into(),
        })
    }

    pub(crate) fn model_index(&self) -> &crate::model::index::ModelIndex {
        &self.index
    }

    pub(crate) fn declaration_key(&self, identity: EffectiveId) -> Option<&DeclarationKey> {
        self.declarations.types.get(&identity)
    }

    /// Whether the object type `identity` is a systems interface, whose
    /// model node is a `model`/`systems_interface` node (FR-094).
    pub(crate) fn is_systems_interface(&self, identity: EffectiveId) -> bool {
        self.declarations
            .types
            .get(&identity)
            .and_then(|key| self.declarations.records.get(key))
            .is_some_and(|record| {
                matches!(record_form(record), Some(("model", "systems_interface")))
            })
    }

    pub(crate) fn field_reference(
        &self,
        key: &DeclarationKey,
    ) -> Option<filament_semantic_value::declaration::FieldRef> {
        let DomainPackageRecord::FieldMember(field) = self.declarations.records.get(key)? else {
            return None;
        };
        let (owner, _) = self
            .declarations
            .types
            .iter()
            .find(|(_, key)| *key == &field.owner)?;
        let name = crate::model::intake::member_identity_name(&field.owner.node, &field.key.node)?;
        Some(filament_semantic_value::declaration::FieldRef::new(
            owner.clone(),
            name,
        ))
    }

    /// The key type of a map-valued clock place field, retained for lowering
    /// its slot-presence binder even though the field is not ordinary data.
    pub(crate) fn clock_map_key_type(
        &self,
        object: &EffectiveId,
        field_name: &str,
        exact: crate::check::exact_ops::Exact<'_>,
    ) -> Result<Option<ValueType>, filament_exact::Stop> {
        let Some(key) = self.clock_map_key(object, field_name) else {
            return Ok(None);
        };
        Ok(match key {
            ValueTypeRef::Native(NativeValueType::Boolean) => Some(ValueType::Boolean),
            ValueTypeRef::Native(NativeValueType::Text | NativeValueType::String) => {
                Some(ValueType::String)
            }
            ValueTypeRef::Native(NativeValueType::Integer) => Some(ValueType::Integer),
            ValueTypeRef::Native(NativeValueType::Uuid) => Some(ValueType::Uuid),
            ValueTypeRef::Native(NativeValueType::Timestamp) => Some(ValueType::Timestamp),
            ValueTypeRef::Native(NativeValueType::Bytes) => Some(ValueType::Bytes),
            ValueTypeRef::Resolved(value_type) => {
                Some(value_type.checked_copy(exact.bounds(), exact.storage())?)
            }
            _ => None,
        })
    }

    /// The declared key type reference of the map-valued clock place field
    /// `field_name` of `object`, through its aliases.
    fn clock_map_key(&self, object: &EffectiveId, field_name: &str) -> Option<&ValueTypeRef> {
        let place = self.places.iter().find(|place| {
            self.conforms(object.clone(), place.owner.clone())
                && matches!(
                    place.path.as_slice(),
                    [ClockPlaceStep::Field(name), ClockPlaceStep::Slot(shape)]
                        if name == field_name && shape.is_map()
                )
        })?;
        let DomainPackageRecord::FieldMember(field) =
            self.declarations.records.get(&place.field)?
        else {
            return None;
        };
        let ValueTypeRef::Package(map_key) = &field.value_type else {
            return None;
        };
        let DomainPackageRecord::MapType(map) = self.declarations.records.get(map_key)? else {
            return None;
        };
        let mut key = &map.keys;
        for _ in 0..=self.declarations.records.len() {
            let ValueTypeRef::Package(alias_key) = key else {
                break;
            };
            let Some(DomainPackageRecord::AliasType(alias)) =
                self.declarations.records.get(alias_key)
            else {
                break;
            };
            key = &alias.target;
        }
        Some(key)
    }

    /// The effective identity of the object type declared under `key`.
    pub(crate) fn effective_id(&self, key: &DeclarationKey) -> Option<EffectiveId> {
        self.declarations
            .types
            .iter()
            .find_map(|(identity, declared)| (declared == key).then_some(identity.clone()))
    }

    /// The field record a staged admission's field identity stands for.
    pub(crate) fn field_key(
        &self,
        field: &filament_semantic_value::declaration::FieldRef,
    ) -> Option<&DeclarationKey> {
        let owner = self.declarations.types.get(&field.owner)?;
        self.declarations
            .records
            .values()
            .find_map(|record| match record {
                DomainPackageRecord::FieldMember(member)
                    if &member.owner == owner
                        && crate::model::intake::member_identity_name(
                            &owner.node,
                            &member.key.node,
                        ) == Some(field.name.as_str()) =>
                {
                    Some(&member.key)
                }
                _ => None,
            })
    }

    pub(crate) fn operation_key(
        &self,
        operation: &filament_checked::model::operation::ClauseOperation,
    ) -> Option<&DeclarationKey> {
        let owner = self.declarations.types.get(operation.declaring())?;
        self.index
            .operations()
            .find(|record| {
                &record.owner == owner
                    && crate::model::intake::member_identity_name(
                        &record.owner.node,
                        &record.key.node,
                    ) == Some(operation.declaration().name())
            })
            .map(|record| &record.key)
    }

    pub(crate) fn reaches_owner(
        &self,
        specific: &DeclarationKey,
        general: &DeclarationKey,
    ) -> bool {
        if specific == general {
            return true;
        }
        let mut visited: std::collections::BTreeSet<&DeclarationKey> =
            std::collections::BTreeSet::new();
        let mut pending = vec![specific];
        while let Some(at) = pending.pop() {
            for parent in self.supertypes.get(at).into_iter().flatten() {
                if parent == general {
                    return true;
                }
                if visited.insert(parent) {
                    pending.push(parent);
                }
            }
        }
        false
    }

    pub(crate) fn narrows_value_type(
        &self,
        child: &crate::model::domain_package::ValueTypeRef,
        parent: &crate::model::domain_package::ValueTypeRef,
    ) -> bool {
        match (child.as_package(), parent.as_package()) {
            (Some(child), Some(parent)) if child != parent => {
                match (
                    self.index.scalar_bounds(child),
                    self.index.scalar_bounds(parent),
                ) {
                    (Some((lower, upper)), Some((parent_lower, parent_upper))) => {
                        parent_lower <= lower && upper <= parent_upper
                    }
                    (None, None) => self.reaches_owner(child, parent),
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// The parent members `target` is judged against from the redefiner's
    /// `owner`, one per lineage: for each direct supertype of `owner` from
    /// which `target`'s owner is reached, the member the staged admission
    /// selects through that first edge. The declared target stands alone
    /// when no edge reaches its owner. A slot two lineages share appears once.
    pub(crate) fn parent_slots<T>(
        &self,
        staged: &mut filament_semantic_value::declaration::PendingTypeEnvironment,
        owner: &DeclarationKey,
        target: &DeclarationKey,
        ancestor_steps: u64,
        mut keep: impl FnMut(&ValueType) -> Result<T, Stop>,
    ) -> Result<Vec<ParentSlot<T>>, ParentSlotFailure> {
        let (Some(target_owner), Some(target_ref), Some(child)) = (
            self.index.member_owner(target),
            self.field_reference(target),
            self.effective_id(owner),
        ) else {
            return Ok(Vec::new());
        };
        // Only object types are staged; a record value type's redefinitions
        // are judged against the declared target alone.
        if !self.index.is_object_type(owner) || !self.index.is_object_type(target_owner) {
            return Ok(Vec::new());
        }
        let mut slots: Vec<ParentSlot<T>> = Vec::new();
        for edge in self.index.direct_supertypes(owner) {
            if edge != target_owner
                && !self
                    .index
                    .conformance_walk(edge, target_owner, ancestor_steps)?
            {
                continue;
            }
            let Some(parent) = self.effective_id(edge) else {
                continue;
            };
            let slot = staged.parent_field(child.clone(), parent, &target_ref, (), ())?;
            if slots.iter().any(|known| known.field == slot.field) {
                continue;
            }
            slots.push(ParentSlot {
                key: self.field_key(&slot.field).cloned(),
                value_type: keep(slot.value_type)?,
                presence: slot.presence,
                field: slot.field,
            });
        }
        Ok(slots)
    }

    /// The parent's declared type and presence of each field the clause's
    /// operation writes, read through the staged admission and keyed by the
    /// context type's own field. Where lineages differ, the type is the first
    /// lineage's and the field stays optional if any lineage is optional.
    pub(crate) fn parent_projections(
        &self,
        context: EffectiveId,
        operation: &filament_checked::model::operation::ClauseOperation,
        staged: &mut filament_semantic_value::declaration::PendingTypeEnvironment,
        ancestor_steps: u64,
        exact: Exact<'_>,
    ) -> Result<
        BTreeMap<
            filament_semantic_value::declaration::FieldRef,
            (ValueType, filament_exact::Presence),
        >,
        ParentSlotFailure,
    > {
        use crate::model::intake::member_identity_name;
        use filament_semantic_value::declaration::FieldRef;

        let (Some(context_key), Some(operation_owner)) = (
            self.declarations.types.get(&context),
            self.declarations.types.get(operation.declaring()),
        ) else {
            return Ok(BTreeMap::new());
        };
        let writer = self
            .declarations
            .records
            .values()
            .find_map(|record| match record {
                DomainPackageRecord::OperationMember(writer)
                    if &writer.owner == operation_owner
                        && member_identity_name(&writer.owner.node, &writer.key.node)
                            == Some(operation.declaration().name()) =>
                {
                    Some(writer)
                }
                _ => None,
            });
        let Some(writer) = writer else {
            return Ok(BTreeMap::new());
        };
        let mut projections = BTreeMap::new();
        for record in self.declarations.records.values() {
            let DomainPackageRecord::FieldMember(field) = record else {
                continue;
            };
            if &field.owner != context_key {
                continue;
            }
            let Some(target) = &field.redefines else {
                continue;
            };
            if !self.index.field_lineage(&field.key).iter().any(|member| {
                writer
                    .effect
                    .written_fields()
                    .any(|written| written == *member)
            }) {
                continue;
            }
            let slots =
                self.parent_slots(staged, &field.owner, target, ancestor_steps, |declared| {
                    declared.checked_copy(exact.bounds(), exact.storage())
                })?;
            let Some(name) = member_identity_name(&field.owner.node, &field.key.node) else {
                continue;
            };
            let presence = if slots
                .iter()
                .any(|slot| slot.presence == filament_exact::Presence::Optional)
            {
                filament_exact::Presence::Optional
            } else {
                filament_exact::Presence::Required
            };
            let Some(first) = slots.into_iter().next() else {
                continue;
            };
            projections.insert(
                FieldRef::new(context.clone(), name),
                (first.value_type, presence),
            );
        }
        Ok(projections)
    }

    /// `domain_package`, admitted with `view`, its own effective view.
    pub fn new(
        domain_package: &DomainPackage,
        view: &EffectiveView,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, ModelAdmissionFailure> {
        if view.model_selection() != &domain_package.model_selection {
            return Err(ForeignView {
                package: Box::new(domain_package.model_selection.clone()),
                view: Box::new(view.model_selection().clone()),
            }
            .into());
        }
        Ok(Self::assemble(
            domain_package,
            view,
            Exact::new(bounds, storage),
        )?)
    }

    /// `view`'s own domain package, admitted with `view`: the package the
    /// view was normalized from, so there is no second package whose
    /// selection could differ.
    pub fn from_view(
        view: &EffectiveView,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, Stop> {
        Self::assemble(view.domain_package(), view, Exact::new(bounds, storage))
    }

    fn assemble(
        domain_package: &DomainPackage,
        view: &EffectiveView,
        exact: Exact<'_>,
    ) -> Result<Self, Stop> {
        use crate::model::accounting::{NormalizationSteps, NormalizationVisitFailure};
        let mut steps = NormalizationSteps::new(*view.effective_limits())
            .with_cancel(exact.bounds().cancel().clone());
        let systems = match crate::model::systems::classify(
            view.shared_model_index().package(),
            &mut steps,
        ) {
            Ok(systems) => Some(systems),
            Err(NormalizationVisitFailure::Limit(_)) => None,
            Err(NormalizationVisitFailure::Stopped(stop)) => return Err(stop),
        };
        Self {
            index: view.shared_model_index().clone(),
            systems,
            normalization_limits: *view.effective_limits(),
            supertypes: view
                .declarations()
                .iter()
                .filter(|entry| entry.is_type())
                .map(|entry| {
                    Ok((
                        entry.original().clone(),
                        entry
                            .derivation(exact.bounds(), exact.storage())?
                            .iter()
                            .filter(|fact| fact.rule == crate::model::key::RULE_INHERIT)
                            .filter_map(|fact| fact.inputs.iter().last().cloned())
                            .collect(),
                    ))
                })
                .collect::<Result<_, Stop>>()?,
            alias: None,
            source_unit: None,
            source_package: None,
            population_bounds: BTreeMap::new(),
            places: Vec::new(),
            source_places: BTreeMap::new(),
            source_field_spans: BTreeMap::new(),
            field_positions: BTreeMap::new(),
            references: Vec::new(),
            declarations: ModelDeclarationTable::new(
                domain_package.model_selection.clone(),
                domain_package
                    .records
                    .iter()
                    .map(|record| (record.key().clone(), record.clone()))
                    .collect(),
                view.type_identities()
                    .iter()
                    .map(|(key, identity)| (identity.clone(), key.clone()))
                    .collect(),
            ),
            dimensions: domain_package.dimensions.clone(),
            units: domain_package.units.clone(),
        }
        .with_places(exact)
    }

    /// The model with its clock places found.
    fn with_places(mut self, exact: Exact<'_>) -> Result<Self, Stop> {
        self.places = self.find_places(exact)?;
        self.references = self.find_references();
        self.field_positions = self.find_field_positions();
        Ok(self)
    }

    /// `domain_package` with the given `EffectiveId` of each object type,
    /// for a fixture whose object types carry fixed identities rather than
    /// ones an effective view computed.
    #[cfg(any(test, feature = "test-support"))]
    pub fn fixture(
        domain_package: &DomainPackage,
        types: impl IntoIterator<Item = (EffectiveId, DeclarationKey)>,
    ) -> Self {
        let exec = crate::check::stage_exec::StageExec::roomy();
        Self {
            index: std::sync::Arc::new(crate::model::index::ModelIndex::build(
                domain_package.clone(),
            )),
            systems: crate::model::systems::classify(
                domain_package,
                &mut crate::model::accounting::NormalizationSteps::new(
                    crate::model::accounting::ModelNormalizationLimits::default(),
                ),
            )
            .ok(),
            normalization_limits: crate::model::accounting::ModelNormalizationLimits::default(),
            supertypes: BTreeMap::new(),
            alias: None,
            source_unit: None,
            source_package: None,
            population_bounds: BTreeMap::new(),
            places: Vec::new(),
            source_places: BTreeMap::new(),
            source_field_spans: BTreeMap::new(),
            field_positions: BTreeMap::new(),
            references: Vec::new(),
            declarations: ModelDeclarationTable::new(
                domain_package.model_selection.clone(),
                domain_package
                    .records
                    .iter()
                    .map(|record| (record.key().clone(), record.clone()))
                    .collect(),
                types.into_iter().collect(),
            ),
            dimensions: domain_package.dimensions.clone(),
            units: domain_package.units.clone(),
        }
        .with_places(Exact::new(exec.bounds(), exec.storage()))
        .expect("a fixture model's places fit value limits no fixture reaches")
    }

    /// This package admitted for the `model` declaration `alias`: FR-115's
    /// `Frame` selection resolves `alias` to this package.
    #[must_use]
    pub fn with_alias(mut self, alias: impl Into<String>) -> Self {
        self.alias = Some(alias.into());
        self
    }

    /// Refresh the source view after its complete member types resolve.
    pub(crate) fn refresh_source_view(
        &mut self,
        view: &EffectiveView,
        places: BTreeMap<NodeKey, SourceClockLayout>,
        field_spans: BTreeMap<DeclarationKey, fsl_foundation::Span>,
        exact: Exact<'_>,
    ) -> Result<(), Stop> {
        self.index = view.shared_model_index().clone();
        self.declarations.records = view
            .domain_package()
            .records
            .iter()
            .map(|record| (record.key().clone(), record.clone()))
            .collect();
        self.source_places = places;
        self.source_field_spans = field_spans;
        self.places = self.find_places(exact)?;
        self.references = self.find_references();
        self.field_positions = self.find_field_positions();
        Ok(())
    }

    /// The named source object's checked node, for the source model's time member.
    pub(crate) fn source_object_time_node(
        &self,
        name: &str,
        exact: Exact<'_>,
    ) -> Result<Option<NodeKey>, Stop> {
        if self.alias() != Some("") {
            return Ok(None);
        }
        for record in self.declarations.records.values() {
            let DomainPackageRecord::ObjectType(object) = record else {
                continue;
            };
            if crate::model::intake::type_identity_segment(&object.key.package, &object.key.node)
                == Some(name)
            {
                if let Some(key) = self.model_node_key(&object.key, exact)? {
                    return Ok(Some(key));
                }
            }
        }
        Ok(None)
    }

    /// The first source member, in authored order, whose value contains a clock.
    pub(crate) fn first_source_clock(&self) -> Option<(String, fsl_foundation::Span)> {
        self.places
            .iter()
            .filter_map(|place| Some((place, *self.source_field_spans.get(&place.field)?)))
            .min_by_key(|(_, span)| span.start)
            .map(|(place, span)| {
                let name = match place.path.first() {
                    Some(ClockPlaceStep::Field(name)) => name.clone(),
                    _ => place.field.node.clone(),
                };
                (name, span)
            })
    }

    /// Clock layouts of admitted model value types, indexed by the same
    /// checked type keys their record fields use.
    pub(crate) fn value_clock_layouts(
        &self,
        needed: &BTreeSet<NodeKey>,
        exact: Exact<'_>,
    ) -> Result<BTreeMap<NodeKey, SourceClockLayout>, Stop> {
        let mut layouts = BTreeMap::new();
        if needed.is_empty() {
            return Ok(layouts);
        }
        for (key, record) in &self.declarations.records {
            if !matches!(
                record,
                DomainPackageRecord::RecordValueType(_)
                    | DomainPackageRecord::TupleValueType(_)
                    | DomainPackageRecord::Enum(_)
            ) {
                continue;
            }
            let Some(identity) = self.effective_id(key) else {
                continue;
            };
            let Some(node) = record_node_key(record, exact.bounds(), exact.storage())? else {
                continue;
            };
            if !needed.contains(&node) {
                continue;
            }
            let root = PackagePlace {
                owner: identity,
                field: key.clone(),
                path: Vec::new(),
                optional: false,
                bit: false,
                case: false,
                aliases: Vec::new(),
                declaring: key.node.clone(),
                members: Vec::new(),
                resolved_slots: BTreeMap::new(),
                source: true,
            };
            let value_ref = crate::model::domain_package::ValueTypeRef::Package(key.clone());
            let Some(reached) = self.rendered(&value_ref, exact)? else {
                continue;
            };
            let mut places = Vec::new();
            self.places_below(
                &value_ref,
                root,
                reached,
                false,
                false,
                &mut Vec::new(),
                &mut places,
                exact,
            )?;
            if !places.is_empty() {
                layouts.insert(
                    node,
                    SourceClockLayout {
                        members: None,
                        identity: key.node.clone(),
                        places: places
                            .into_iter()
                            .map(|place| SourceClockPlace {
                                path: place.path,
                                optional: place.optional,
                                bit: place.bit,
                                case: place.case,
                                members: place.members,
                                slots: place.resolved_slots,
                            })
                            .collect(),
                    },
                );
            }
        }
        Ok(layouts)
    }

    /// This source model as the source model of the package named `package`.
    #[must_use]
    pub(crate) fn of_package(mut self, package: &str) -> Self {
        self.source_package = Some(package.to_owned());
        self
    }

    /// This source model as declared by `unit`.
    #[must_use]
    pub(crate) fn declared_in(
        mut self,
        unit: &fsl_foundation::source::provenance::RawSourceRef,
    ) -> Self {
        self.source_unit = Some(unit.clone());
        self
    }

    /// Whether `unit` sees this model's source declarations. A model that
    /// is no source model, or a source model of a single-unit package, is
    /// seen by every unit; a unit-scoped source model is seen only by its
    /// declaring unit, so a caller that names no unit sees none of it.
    pub(crate) fn visible_in(
        &self,
        unit: Option<&fsl_foundation::source::provenance::RawSourceRef>,
    ) -> bool {
        match (&self.source_unit, unit) {
            (Some(declaring), Some(unit)) => declaring == unit,
            (Some(_), None) => false,
            (None, _) => true,
        }
    }

    /// This package with the authored population bounds the unit's `bound`
    /// declarations resolved to it (FR-380).
    #[must_use]
    pub(crate) fn with_population_bounds(
        mut self,
        bounds: BTreeMap<DeclarationKey, AuthoredBound>,
    ) -> Self {
        self.population_bounds = bounds;
        self
    }

    /// Every authored population bound of this package (FR-380).
    pub(crate) fn population_bounds(&self) -> impl Iterator<Item = &AuthoredBound> {
        self.population_bounds.values()
    }

    /// The authored bound of the population `population`, if the unit
    /// bounds it (FR-380).
    pub(crate) fn population_bound(&self, population: &DeclarationKey) -> Option<&AuthoredBound> {
        self.population_bounds.get(population)
    }

    /// The declared position of the field `name` of `owner`, from the index
    /// of every field record found once per model.
    pub(crate) fn field_position(&self, owner: &DeclarationKey, name: &str) -> Option<usize> {
        self.field_positions
            .get(&(owner.clone(), name.to_owned()))
            .copied()
    }

    /// Each field record's declared position, by `(owner, field name)`.
    fn find_field_positions(&self) -> BTreeMap<(DeclarationKey, String), usize> {
        self.declarations
            .records
            .values()
            .filter_map(|record| match record {
                DomainPackageRecord::FieldMember(field) => Some((
                    (
                        field.owner.clone(),
                        field.key.node.rsplit('/').next()?.to_owned(),
                    ),
                    field.position,
                )),
                _ => None,
            })
            .collect()
    }

    /// The effective identity of `key` when it declares an object type.
    pub(crate) fn object_type_id(&self, key: &DeclarationKey) -> Option<EffectiveId> {
        matches!(
            self.declarations.records.get(key),
            Some(DomainPackageRecord::ObjectType(_))
        )
        .then(|| self.effective_id(key))
        .flatten()
    }

    /// The distinct exports named `name`, in canonical declaration-key order.
    /// Inline relationships use their canonical declared name; root exports,
    /// including systems connections, use their artifact identifier.
    #[ix_trace_rs::string_edge]
    #[implements("FR-056-AC-5", "FR-056-AC-76")]
    pub(crate) fn export_candidates(
        &self,
        name: &str,
        exact: Exact<'_>,
    ) -> Result<Vec<&DomainPackageRecord>, Stop> {
        // The declaration map already deduplicates and orders canonical keys.
        let mut candidates = Vec::new();
        for record in self.declarations.records.values() {
            let written = match record {
                DomainPackageRecord::Relationship(relationship)
                    if relationship.declared_at.is_some() =>
                {
                    Self::relationship_export_name(relationship, exact)?
                }
                _ => {
                    let key = record.key();
                    crate::model::intake::type_identity_segment(&key.package, &key.node)
                }
            };
            if written == Some(name) {
                candidates.push(record);
            }
        }
        Ok(candidates)
    }

    /// Every model export and its declaration key. Inline relationships use
    /// the same owner/name/target spelling as declaration lookup.
    pub(crate) fn exported_records(
        &self,
        exact: Exact<'_>,
    ) -> Result<Vec<(&str, &DeclarationKey)>, Stop> {
        let mut exported = Vec::new();
        for (key, record) in &self.declarations.records {
            let name = match record {
                DomainPackageRecord::Relationship(relationship)
                    if relationship.declared_at.is_some() =>
                {
                    Self::relationship_export_name(relationship, exact)?
                }
                _ => crate::model::intake::type_identity_segment(&key.package, &key.node),
            };
            if let Some(name) = name {
                exported.push((name, key));
            }
        }
        Ok(exported)
    }

    /// The source identifier between the complete known owner and target.
    /// End roles are independent navigation names and are never export aliases.
    #[ix_trace_rs::string_edge]
    #[implements("FR-056-AC-76")]
    fn relationship_export_name<'r>(
        relationship: &'r RelationshipRecord,
        exact: Exact<'_>,
    ) -> Result<Option<&'r str>, Stop> {
        let Some(name) = Self::relationship_export_spelling(relationship) else {
            return Ok(None);
        };
        let identifier = filament_exact::is_identifier(name, exact.bounds(), exact.storage())?;
        Ok(identifier.then_some(name))
    }

    /// The text between the complete known owner and target of an inline
    /// relationship's key, before it is checked to be an identifier.
    #[ix_trace_rs::string_edge]
    fn relationship_export_spelling(relationship: &RelationshipRecord) -> Option<&str> {
        let owner = &relationship.declared_at.as_ref()?.owner;
        let owner = crate::model::intake::type_identity_segment(&owner.package, &owner.node)?;
        let target = &relationship.target.type_identity;
        let target = crate::model::intake::type_identity_segment(&target.package, &target.node)?;
        relationship
            .key
            .node
            .strip_prefix("ix://")?
            .strip_prefix(&relationship.key.package)?
            .strip_prefix("/relationship/")?
            .strip_prefix(owner)?
            .strip_prefix('-')?
            .strip_suffix(target)?
            .strip_suffix('-')
    }

    /// The declaration key of the type `id`, when this package declares it.
    pub(crate) fn type_key(&self, id: EffectiveId) -> Option<&DeclarationKey> {
        self.declarations.types.get(&id)
    }

    /// The synthetic package of a unit's `object` declarations, for the
    /// source model.
    pub(crate) fn source_package(&self) -> Option<&DomainPackage> {
        (self.alias.as_deref() == Some(super::super::source_model::ALIAS))
            .then(|| self.index.package())
    }

    /// The identity of this unit's source when this is its synthetic source
    /// model.
    pub(crate) fn source_identity(&self) -> Option<&str> {
        self.source_unit.as_ref().map(|source| source.identity())
    }

    /// The alias of the `model` declaration this package is admitted for,
    /// if any.
    pub(crate) fn alias(&self) -> Option<&str> {
        self.alias.as_deref()
    }

    /// The package operations a tick source's `operation`,
    /// `Owner::operation`, or `M::Owner::operation` name can denote. The
    /// returned declaration identities distinguish a resolved operation
    /// from merely retaining its source spelling.
    pub(crate) fn tick_operation_keys(&self, written: &NameForm) -> Vec<&DeclarationKey> {
        let (owner, operation) = match &written.segments[..] {
            [operation] => (None, operation.as_str()),
            [owner, operation] => (Some(owner.as_str()), operation.as_str()),
            [qualifier, owner, operation] if self.alias() == Some(qualifier.as_str()) => {
                (Some(owner.as_str()), operation.as_str())
            }
            _ => return Vec::new(),
        };
        let owners: Vec<&DeclarationKey> = owner
            .into_iter()
            .flat_map(|name| {
                self.operation_owners()
                    .filter(move |(key, _)| key.node.rsplit('/').next() == Some(name))
                    .map(|(key, _)| key)
            })
            .collect();
        if owner.is_some() && owners.is_empty() {
            return Vec::new();
        }
        let candidates: Vec<_> = self
            .index
            .operations()
            .filter(|record| {
                (owner.is_none()
                    || owners
                        .iter()
                        .any(|target| self.reaches_owner(target, &record.owner)))
                    && crate::model::intake::member_identity_name(
                        &record.owner.node,
                        &record.key.node,
                    ) == Some(operation)
            })
            .collect();
        candidates
            .iter()
            .filter(|record| {
                owner.is_none()
                    || owners.len() != 1
                    || !candidates.iter().any(|other| {
                        other.key != record.key
                            && other.owner != record.owner
                            && self.reaches_owner(&other.owner, &record.owner)
                    })
            })
            .map(|record| &record.key)
            .collect()
    }

    /// The domain package's model selection.
    pub fn selection(&self) -> &DomainPackageRef {
        &self.declarations.selection
    }

    pub(crate) fn declaration_table(&self) -> &ModelDeclarationTable {
        &self.declarations
    }

    pub(crate) fn authored_population_bounds(&self) -> &BTreeMap<DeclarationKey, AuthoredBound> {
        &self.population_bounds
    }

    /// Source type names retained for diagnostics, independent of this model's identities.
    pub fn source_spellings(&self) -> &crate::model::spelling::SourceSpellings {
        self.index.source_spellings()
    }

    /// Whether `other` admits the same package content, whatever alias
    /// selects it.
    pub(crate) fn same_package(&self, other: &Self) -> bool {
        self.declarations.records == other.declarations.records
            && self.dimensions == other.dimensions
            && self.units == other.units
            && self.declarations.types == other.declarations.types
    }

    /// Direct operations in the admitted domain document's declaration order.
    pub(crate) fn plan_operation_order(&self) -> Vec<(EffectiveId, String)> {
        self.index
            .package()
            .records
            .iter()
            .filter_map(|record| {
                let DomainPackageRecord::OperationMember(operation) = record else {
                    return None;
                };
                self.object_type_id(&operation.owner)?;
                self.operation_anchor_declaration(&operation.key)
            })
            .collect()
    }

    /// Authored parameter positions for planning refusals, keyed by the
    /// declared operation and parameter rather than the selecting grammar.
    pub(crate) fn plan_parameter_origins(
        &self,
    ) -> Vec<((EffectiveId, String, String), serde_json::Value)> {
        let package = self.index.package();
        let mut origins = Vec::new();
        for record in &package.records {
            let DomainPackageRecord::OperationMember(operation) = record else {
                continue;
            };
            let Some((declaring, name)) = self.operation_anchor_declaration(&operation.key) else {
                continue;
            };
            for parameter in &operation.parameters {
                let Some(parameter_name) = crate::model::intake::member_identity_name(
                    &operation.key.node,
                    &parameter.key.node,
                ) else {
                    continue;
                };
                if let Some(original) = package.original(&parameter.key) {
                    origins.push((
                        (declaring.clone(), name.clone(), parameter_name.to_owned()),
                        original.origin.clone(),
                    ));
                }
            }
        }
        origins
    }

    /// Every object type of this package: its declaration key and its
    /// effective identity.
    pub(crate) fn object_types(&self) -> impl Iterator<Item = (&DeclarationKey, EffectiveId)> {
        self.declarations.object_types()
    }

    /// Every state-machine declaration of this package and its effective
    /// identity. Refinement field-set rows address these declarations through
    /// the same field type environment as object-type rows.
    pub(crate) fn state_machine_types(
        &self,
    ) -> impl Iterator<Item = (&DeclarationKey, EffectiveId)> {
        self.declarations.types
            .iter()
            .filter(|(_, key)| {
                matches!(self.declarations.records.get(*key), Some(DomainPackageRecord::StateMachine(_)))
                    // A refinement object row maps a state-machine *field
                    // set*. A machine with no fields has no such set to map.
                    && self.declarations.records.values().any(|record| {
                        matches!(record, DomainPackageRecord::FieldMember(field) if &field.owner == *key)
                    })
            })
            .map(|(id, key)| (key, id.clone()))
    }

    /// Match the unit's type binding against this selection's object rows.
    /// Equal final name segments across packages do not confer membership.
    #[implements("FR-230-AC-73", "FR-230-AC-74")]
    pub(crate) fn qualified_time_node(
        &self,
        owner: &fsl_forms::DeclaredName,
        binding: Option<&EffectiveId>,
        exact: Exact<'_>,
    ) -> Result<Result<NodeKey, crate::check::TemporalCause>, Stop> {
        use crate::check::TemporalCause;
        let invalid = TemporalCause::InvalidTimeOwner {
            name: owner.name.clone(),
            span: owner.span,
        };
        let Some(declaration) = binding.and_then(|id| self.declarations.types.get(id)) else {
            return Ok(Err(invalid));
        };
        let mut candidates = Vec::new();
        for (key, _) in self.object_types().filter(|(key, _)| *key == declaration) {
            if let Some(node) = self.model_node_key(key, exact)? {
                candidates.push(node);
            }
        }
        let mut candidates = candidates.into_iter();
        let Some(node) = candidates.next() else {
            return Ok(Err(invalid));
        };
        if candidates.next().is_some() {
            return Ok(Err(TemporalCause::AmbiguousTimedModel {
                name: owner.name.clone(),
                span: owner.span,
            }));
        }
        Ok(Ok(node))
    }

    /// Every semantic object-type model node in this selected package, in
    /// declaration-key order. FR-230 resolves a bare time-source alias only when
    /// this package names exactly one such node.
    pub(crate) fn object_type_model_node_keys(
        &self,
        exact: Exact<'_>,
    ) -> Result<Vec<NodeKey>, Stop> {
        self.declarations.object_type_model_node_keys(
            self.alias.as_deref(),
            self.source_package.as_deref(),
            exact.bounds(),
            exact.storage(),
        )
    }

    /// The key of `declaration`'s model node, minted by the same recipe
    /// [`Lowering::model_node`] uses, without adding a node to any graph.
    /// `None` when this package does not declare `declaration`, or declares
    /// it as a record kind no checked node names.
    pub(crate) fn model_node_key(
        &self,
        declaration: &DeclarationKey,
        exact: Exact<'_>,
    ) -> Result<Option<NodeKey>, Stop> {
        self.declarations.model_node_key(
            declaration,
            self.alias.as_deref(),
            self.source_package.as_deref(),
            exact.bounds(),
            exact.storage(),
        )
    }

    /// The object type a `terminal` declaration's model node names (FR-411):
    /// the one object type the package's populations range over (FR-124),
    /// else its least object type by declaration key, so that a model with
    /// no population still names a model node. FSpec FR-476 does not say
    /// which model node a `terminal any` over several object types names;
    /// the least is the current choice until STD-492 settles it.
    pub(crate) fn terminal_object(&self) -> Option<EffectiveId> {
        let populated = self.population_objects();
        let mut populated = populated.iter();
        match (populated.next(), populated.next()) {
            (Some(only), None) => Some(only.clone()),
            _ => self
                .object_types()
                .min_by(|(left, _), (right, _)| left.cmp(right))
                .map(|(_, id)| id),
        }
    }

    /// The declaring object type's effective identity and operation name for
    /// one admitted FCD operation member.
    pub(crate) fn operation_anchor_declaration(
        &self,
        key: &DeclarationKey,
    ) -> Option<(EffectiveId, String)> {
        let Some(DomainPackageRecord::OperationMember(operation)) =
            self.declarations.records.get(key)
        else {
            return None;
        };
        let declaring = self.effective_id(&operation.owner)?;
        let name = crate::model::intake::member_identity_name(&operation.owner.node, &key.node)?;
        Some((declaring, name.to_owned()))
    }

    /// Every operation owner of this package that `M::T::op` can name: an
    /// object type, a process or a state machine (FR-104, FR-115, FR-121),
    /// with its declaration key and effective identity.
    pub(crate) fn operation_owners(&self) -> impl Iterator<Item = (&DeclarationKey, EffectiveId)> {
        self.declarations
            .types
            .iter()
            .filter(|(_, key)| {
                matches!(
                    self.declarations.records.get(*key),
                    Some(
                        DomainPackageRecord::ObjectType(_)
                            | DomainPackageRecord::Process(_)
                            | DomainPackageRecord::StateMachine(_)
                    )
                )
            })
            .map(|(id, key)| (key, id.clone()))
    }

    /// The declaration key of every top-level declaration of this package
    /// that is not an operation owner (a value type, an enum, a record, ...):
    /// the nodes that cannot declare operations a frame names.
    pub(crate) fn non_owner_declarations(&self) -> impl Iterator<Item = &DeclarationKey> {
        self.declarations
            .records
            .iter()
            .filter(|(_, record)| {
                !matches!(
                    record,
                    DomainPackageRecord::ObjectType(_)
                        | DomainPackageRecord::Process(_)
                        | DomainPackageRecord::StateMachine(_)
                )
            })
            .map(|(key, _)| key)
    }

    /// Every relationship declaration in this model package. Relationship
    /// nodes are model-owned graph roots even when no checked expression has
    /// a relationship-typed operand to name them.
    pub(crate) fn relationship_declarations(&self) -> impl Iterator<Item = &DeclarationKey> {
        self.declarations
            .records
            .iter()
            .filter_map(|(key, record)| {
                matches!(record, DomainPackageRecord::Relationship(_)).then_some(key)
            })
    }

    /// The record `key` names in this package.
    pub(super) fn record(&self, key: &DeclarationKey) -> Option<&DomainPackageRecord> {
        self.declarations.records.get(key)
    }

    /// FR-104: every population declaration of this package that covers the
    /// object type `target`: one of its member types is `target` itself or
    /// a proper supertype of it, by `conforms` (FR-084's `allInstances<T>`
    /// conformance, not exact identity -- a clause over a subtype still
    /// ranges over its supertype's population). Each is paired with its
    /// ordinal among the package's population declarations in ascending
    /// `DeclarationKey` order (its own `Ord`: `package`, then `node`), and
    /// the `EffectiveId` of the population's *canonical* member type: the
    /// least of its declared member types in ascending `DeclarationKey`
    /// order, whatever the clause's context (SR-736 FND-010, FND-011). A
    /// population with several declared member types would otherwise key
    /// its one domain by a different node per covering member -- one
    /// canonical node per population, chosen without regard to which member
    /// actually covers `target`, keeps every clause over any member giving
    /// the same domain key. The ordinal is stable within this package's
    /// digest only. A domain package population declares no maximum (the
    /// Semantic IR `population` record has no such member), so each one is
    /// an unbounded `Population(None)` domain unless the unit authors a
    /// bound on it (FR-380), which is paired with it here.
    #[allow(clippy::type_complexity)]
    pub(crate) fn populations_of(
        &self,
        target: EffectiveId,
        conforms: impl Fn(&EffectiveId, &EffectiveId) -> Result<bool, Stop>,
    ) -> Result<Vec<(usize, &DeclarationKey, EffectiveId, Option<&AuthoredBound>)>, Stop> {
        self.declarations
            .populations_of(&target, &self.population_bounds, conforms)
    }

    /// FR-391: every population of this package as a population position
    /// names it: the name past the package's identity, its ordinal and
    /// canonical member (as [`Self::population_domains`] gives them), the
    /// effective identity of each declared member type this package admits,
    /// and the unit's authored bound on it (FR-380).
    pub(crate) fn named_populations(&self) -> impl Iterator<Item = NamedPopulationRecord<'_>> {
        self.population_domains()
            .filter_map(move |(ordinal, record, canonical)| {
                let name = crate::model::intake::type_identity_segment(
                    &record.key.package,
                    &record.key.node,
                )?;
                let members = record
                    .member_types
                    .iter()
                    .filter_map(|member| {
                        self.declarations
                            .types
                            .iter()
                            .find_map(|(id, declared)| (declared == member).then_some(id.clone()))
                    })
                    .collect();
                Some(NamedPopulationRecord {
                    name,
                    key: &record.key,
                    ordinal,
                    canonical,
                    members,
                    bound: self.population_bounds.get(&record.key),
                })
            })
    }

    /// FR-150: each object type of this package that a `symmetric`
    /// population covers, with the least such population's declaration key.
    /// A population covers a type as in [`Self::populations_of`]: a member
    /// type is the type itself or a supertype of it, by `conforms`.
    pub(crate) fn symmetric_object_types(
        &self,
        conforms: impl Fn(&EffectiveId, &EffectiveId) -> Result<bool, Stop>,
    ) -> Result<Vec<(EffectiveId, DeclarationKey)>, Stop> {
        let symmetric: Vec<&PopulationRecord> = self
            .population_domains()
            .map(|(_, population, _)| population)
            .filter(|population| population.symmetric)
            .collect();
        let mut objects = Vec::new();
        for (_, target) in self.object_types() {
            // The population covers `target` as `populations_of` does, and
            // also a supertype of a member type: a `Reference<Super>` may
            // hold an object of the population.
            let covers = |member: &DeclarationKey| -> Result<bool, Stop> {
                for (id, declared) in &self.declarations.types {
                    if declared == member
                        && (*id == target || conforms(&target, id)? || conforms(id, &target)?)
                    {
                        return Ok(true);
                    }
                }
                Ok(false)
            };
            'populations: for population in &symmetric {
                for member in &population.member_types {
                    if covers(member)? {
                        objects.push((target.clone(), population.key.clone()));
                        break 'populations;
                    }
                }
            }
        }
        Ok(objects)
    }

    /// FR-124: the canonical member object type of each population of this
    /// package, once each, in ascending order: the objects the package's
    /// state is made of.
    pub(crate) fn population_objects(&self) -> std::collections::BTreeSet<EffectiveId> {
        self.population_domains()
            .map(|(_, _, canonical)| canonical)
            .collect()
    }

    /// The authored clock members of each source record, tuple and union
    /// that holds a clock directly.
    pub(crate) fn source_clock_members(
        &self,
    ) -> impl Iterator<Item = (&NodeKey, &SourceClockMembers)> {
        self.source_places
            .iter()
            .filter_map(|(key, layout)| Some((key, layout.members.as_ref()?)))
    }

    /// FR-230 "Places": every clock place of an object type of this
    /// package, in ascending declaration-key order of the object's fields
    /// and, below a field, of each record's fields. A field typed `Clock` is
    /// one place; records and tuples contribute their component places,
    /// unions guard a payload place by its case, and collections contribute
    /// one instance of each place per live element.
    pub(crate) fn clock_places(&self) -> &[PackagePlace] {
        &self.places
    }

    /// The clock places [`Self::clock_places`] lists, found from `records`.
    fn find_places(&self, exact: Exact<'_>) -> Result<Vec<PackagePlace>, Stop> {
        let mut places = Vec::new();
        for record in self.declarations.records.values() {
            let DomainPackageRecord::FieldMember(field) = record else {
                continue;
            };
            let Some(owner) = self.object_type_id(&field.owner) else {
                continue;
            };
            let Some(name) =
                crate::model::intake::member_identity_name(&field.owner.node, &field.key.node)
            else {
                continue;
            };
            let root = PackagePlace {
                owner,
                field: field.key.clone(),
                path: vec![ClockPlaceStep::Field(name.to_owned())],
                optional: false,
                bit: false,
                case: false,
                aliases: Vec::new(),
                declaring: field.owner.node.clone(),
                members: Vec::new(),
                resolved_slots: BTreeMap::new(),
                source: self.source_package.is_some(),
            };
            self.places_of(field, root, &mut Vec::new(), &mut places, exact)?;
        }
        Ok(places)
    }

    /// `value_type` rendered for a `resolved_path` row (FSpec FR-322
    /// "Timed-model nodes"): `Clock` and natives by their `ix://filament/native`
    /// identity, a package type by its identity, an alias as the type it
    /// aliases, a package sequence type as `Sequence<items>`, and a package
    /// map type as `Map<keys, values>`.
    #[implements("FR-356-AC-11")]
    fn rendered(
        &self,
        value_type: &crate::model::domain_package::ValueTypeRef,
        exact: Exact<'_>,
    ) -> Result<Option<String>, Stop> {
        use crate::model::domain_package::ValueTypeRef;
        // The key types of the map types met on the way down, outermost
        // first: each wraps the text of its values when the walk comes back.
        // Descending into a map's values starts a fresh count of sequence
        // wrappers and of alias steps, and drops the wrappers before the map.
        let mut maps: Vec<&ValueTypeRef> = Vec::new();
        let mut wrappers = 0_usize;
        let mut named = value_type;
        let mut steps = 0_usize;
        let base = loop {
            steps += 1;
            match named {
                ValueTypeRef::Clock => break Some("ix://filament/native/Clock".to_owned()),
                ValueTypeRef::Native(native) => {
                    break Some(format!("ix://filament/native/{}", native.as_str()));
                }
                ValueTypeRef::Unit(name) => break Some(name.clone()),
                ValueTypeRef::Resolved(value_type) => {
                    break self.resolved_identity(value_type, exact)?
                }
                ValueTypeRef::Package(key) => match self.declarations.records.get(key) {
                    Some(DomainPackageRecord::AliasType(alias))
                        if steps <= self.declarations.records.len() =>
                    {
                        named = &alias.target;
                    }
                    Some(DomainPackageRecord::SequenceType(sequence))
                        if steps <= self.declarations.records.len() && sequence.items != *named =>
                    {
                        wrappers += 1;
                        named = &sequence.items;
                    }
                    Some(DomainPackageRecord::MapType(map)) => {
                        maps.push(&map.keys);
                        wrappers = 0;
                        steps = 0;
                        named = &map.values;
                    }
                    _ => break Some(key.node.clone()),
                },
            }
        };
        // Each map wraps the text of its values as `Map<key, values>`; the
        // text is written once, outermost map first, so the cost does not
        // grow with the square of the nesting.
        let Some(base) = base else {
            return Ok(None);
        };
        let base = (0..wrappers).fold(base, |inner, _| format!("Sequence<{inner}>"));
        let mut text = String::with_capacity(base.len() + 8 * maps.len());
        for keys in &maps {
            text.push_str("Map<");
            let Some(key) = rendered_map_key_name(&self.declarations.records, keys) else {
                return Ok(None);
            };
            text.push_str(&key);
            text.push_str(", ");
        }
        text.push_str(&base);
        text.extend(std::iter::repeat_n('>', maps.len()));
        Ok(Some(text))
    }

    /// The places a member `field` holds below `at`, which already names the
    /// member itself. `visiting` holds the record types on the path, so a
    /// recursive record holds no place twice.
    fn places_of<'m>(
        &'m self,
        field: &'m crate::model::domain_package::FieldMemberRecord,
        at: PackagePlace,
        visiting: &mut Vec<&'m DeclarationKey>,
        places: &mut Vec<PackagePlace>,
        exact: Exact<'_>,
    ) -> Result<(), Stop> {
        self.walk_places(PlaceNode::Field { field, at }, visiting, places, exact)
    }

    /// The places a value of type `value_ref` holds below `at`, which already
    /// names the member holding it. `reached` is the rendered type `at` ends
    /// at, `above` whether an optional member is above the member and `own`
    /// whether the member itself is optional.
    #[allow(clippy::too_many_arguments)]
    fn places_below<'m>(
        &'m self,
        value_ref: &'m crate::model::domain_package::ValueTypeRef,
        at: PackagePlace,
        reached: String,
        above: bool,
        own: bool,
        visiting: &mut Vec<&'m DeclarationKey>,
        places: &mut Vec<PackagePlace>,
        exact: Exact<'_>,
    ) -> Result<(), Stop> {
        let node = PlaceNode::Below {
            value_ref,
            at,
            reached,
            above,
            own,
        };
        self.walk_places(node, visiting, places, exact)
    }

    /// The place walk over the member and type graph (FR-356-AC-9): a fold,
    /// so the native stack does not grow with the nesting of the types.
    fn walk_places<'m>(
        &'m self,
        node: PlaceNode<'m>,
        visiting: &mut Vec<&'m DeclarationKey>,
        places: &mut Vec<PackagePlace>,
        exact: Exact<'_>,
    ) -> Result<(), Stop> {
        let mut walk = PlaceWalk {
            model: self,
            visiting,
            places,
            exact,
        };
        fold(&mut walk, node)
    }

    /// The field step of [`Self::places_of`]; the type it holds is the one
    /// child.
    fn enter_field<'m>(
        &'m self,
        field: &'m crate::model::domain_package::FieldMemberRecord,
        mut at: PackagePlace,
        kids: &mut Kids<'_, '_, PlaceNode<'m>>,
        exact: Exact<'_>,
    ) -> Result<Entered<bool, ()>, Stop> {
        // The field step's row: the member's declared type, its collection
        // or `Option` around the type it holds.
        let Some(declared) = self.rendered(&field.value_type, exact)? else {
            return Ok(Entered::Done(()));
        };
        let resolved = matches!(
            &field.value_type,
            crate::model::domain_package::ValueTypeRef::Resolved(_)
        );
        let element_identity = declared.clone();
        let member_type = field_member_type(field, declared);
        at.members
            .push((member_type.clone(), Some(field.key.node.clone())));
        let mut reached = member_type;
        if !single(field) {
            at.path.push(ClockPlaceStep::Slot(
                filament_checked::construct::clock_collection_shape(
                    field.multiplicity.ordered,
                    field.multiplicity.unique,
                    field.multiplicity.lower,
                    field.multiplicity.upper,
                    false,
                ),
            ));
            reached = if resolved {
                element_identity
            } else {
                element_type(&reached).to_owned()
            };
            if resolved {
                at.resolved_slots
                    .insert(at.path.len().saturating_sub(1), reached.clone());
            }
            at.members.push((reached.clone(), None));
        }
        let above = at.optional;
        let own = matches!(field.presence, filament_exact::Presence::Optional);
        at.optional |= own;
        kids.push(PlaceNode::Below {
            value_ref: &field.value_type,
            at,
            reached,
            above,
            own,
        });
        Ok(Entered::Open(false))
    }

    /// The type step of [`Self::places_below`]: a clock is a place, a record,
    /// tuple or map names the places below it as children, and `visiting`
    /// holds the type until the children are done (the frame is `true`).
    #[allow(clippy::too_many_arguments)]
    fn enter_below<'m>(
        &'m self,
        value_ref: &'m crate::model::domain_package::ValueTypeRef,
        mut at: PackagePlace,
        mut reached: String,
        above: bool,
        own: bool,
        visiting: &mut Vec<&'m DeclarationKey>,
        places: &mut Vec<PackagePlace>,
        kids: &mut Kids<'_, '_, PlaceNode<'m>>,
        exact: Exact<'_>,
    ) -> Result<Entered<bool, ()>, Stop> {
        use crate::model::domain_package::ValueTypeRef;
        // A package sequence type is a slot of an unbounded sequence of its
        // items (FSpec FR-154), a chain of them one slot each, and a package
        // alias the type it aliases.
        let Some((value_type, sequences)) =
            crate::model::domain_package::unaliased(value_ref, |key| {
                self.declarations.records.get(key)
            })
        else {
            return Ok(Entered::Done(()));
        };
        // Every alias on the way to the clock.
        let mut named = value_ref;
        let mut steps = 0_usize;
        while let ValueTypeRef::Package(key) = named {
            steps += 1;
            if steps > self.declarations.records.len() {
                break;
            }
            named = match self.declarations.records.get(key) {
                Some(DomainPackageRecord::AliasType(alias)) => {
                    at.aliases.push(key.clone());
                    &alias.target
                }
                Some(DomainPackageRecord::SequenceType(sequence)) if sequence.items != *named => {
                    &sequence.items
                }
                _ => break,
            };
        }
        for _ in 0..sequences {
            at.path.push(ClockPlaceStep::Slot(
                filament_checked::construct::clock_collection_shape(true, false, 0, None, false),
            ));
            reached = element_type(&reached).to_owned();
            at.members.push((reached.clone(), None));
        }
        let key = match value_type {
            ValueTypeRef::Clock => {
                at.bit = own && !above;
                places.push(at);
                return Ok(Entered::Done(()));
            }
            ValueTypeRef::Package(key) => key,
            ValueTypeRef::Resolved(value_type) => {
                self.resolved_places(value_type, at, places, exact)?;
                return Ok(Entered::Done(()));
            }
            ValueTypeRef::Native(_) | ValueTypeRef::Unit(_) => return Ok(Entered::Done(())),
        };
        match self.declarations.records.get(key) {
            Some(DomainPackageRecord::TupleValueType(_)) if !visiting.contains(&key) => {
                visiting.push(key);
                let mut positions: Vec<_> = self
                    .declarations
                    .records
                    .values()
                    .filter_map(|record| match record {
                        DomainPackageRecord::TuplePosition(position) if &position.owner == key => {
                            Some(position)
                        }
                        _ => None,
                    })
                    .collect();
                positions.sort_by_key(|position| position.ordinal);
                for position in positions {
                    let mut below = at.clone();
                    below
                        .path
                        .push(ClockPlaceStep::Field(position.ordinal.to_string()));
                    let Some(declared) = self.rendered(&position.value_type, exact)? else {
                        continue;
                    };
                    below
                        .members
                        .push((declared.clone(), Some(position.key.node.clone())));
                    kids.push(PlaceNode::Below {
                        value_ref: &position.value_type,
                        at: below,
                        reached: declared,
                        above: above || own,
                        own: false,
                    });
                }
                Ok(Entered::Open(true))
            }
            // A variant type: each case whose payload is `Clock` is a place
            // guarded by the case.
            Some(DomainPackageRecord::Enum(variant_type)) => {
                for record in self.declarations.records.values() {
                    let DomainPackageRecord::Variant(case) = record else {
                        continue;
                    };
                    let clock = case.owner == variant_type.key
                        && case.payload_type.as_ref().is_some_and(|payload| {
                            crate::model::domain_package::unaliased(payload, |key| {
                                self.declarations.records.get(key)
                            }) == Some((&ValueTypeRef::Clock, 0))
                        });
                    if clock {
                        let mut below = at.clone();
                        below.path.push(ClockPlaceStep::Union(case.case.clone()));
                        below.members.push((
                            "ix://filament/native/Clock".to_owned(),
                            Some(case.key.node.clone()),
                        ));
                        below.case = !below.optional;
                        below.optional = true;
                        places.push(below);
                    }
                }
                Ok(Entered::Done(()))
            }
            Some(DomainPackageRecord::RecordValueType(_)) if !visiting.contains(&key) => {
                visiting.push(key);
                for record in self.declarations.records.values() {
                    let DomainPackageRecord::FieldMember(inner) = record else {
                        continue;
                    };
                    if &inner.owner != key {
                        continue;
                    }
                    let Some(name) =
                        crate::model::intake::member_identity_name(&key.node, &inner.key.node)
                    else {
                        continue;
                    };
                    let mut below = at.clone();
                    below.path.push(ClockPlaceStep::Field(name.to_owned()));
                    kids.push(PlaceNode::Field {
                        field: inner,
                        at: below,
                    });
                }
                Ok(Entered::Open(true))
            }
            // A package map type: each entry the map holds is a slot selected
            // by its key (FR-230 "Clock collections"), the clocks of its value
            // type below it. The key is never a position and a key place has
            // no place id.
            Some(DomainPackageRecord::MapType(map)) if !visiting.contains(&key) => {
                visiting.push(key);
                at.path.push(ClockPlaceStep::Slot(
                    filament_checked::construct::clock_collection_shape(
                        false, true, map.lower, map.upper, true,
                    ),
                ));
                let Some(values) = self.rendered(&map.values, exact)? else {
                    visiting.pop();
                    return Ok(Entered::Done(()));
                };
                at.members.push((values.clone(), None));
                kids.push(PlaceNode::Below {
                    value_ref: &map.values,
                    at,
                    reached: values,
                    above,
                    own: false,
                });
                Ok(Entered::Open(true))
            }
            _ => Ok(Entered::Done(())),
        }
    }

    fn resolved_places(
        &self,
        value_type: &ValueType,
        at: PackagePlace,
        places: &mut Vec<PackagePlace>,
        exact: Exact<'_>,
    ) -> Result<(), Stop> {
        let mut pending = vec![(value_type, at)];
        while let Some((value_type, mut at)) = pending.pop() {
            match value_type {
                ValueType::Option(payload) => {
                    at.optional = true;
                    pending.push((payload, at));
                }
                ValueType::Collection(collection) => {
                    let (min, max) = collection
                        .bound()
                        .map_or((0, None), |bound| (bound.minimum(), Some(bound.maximum())));
                    at.path.push(ClockPlaceStep::Slot(
                        filament_checked::construct::clock_collection_shape(
                            collection.kind().is_ordered(),
                            collection.kind().is_unique(),
                            min,
                            max,
                            false,
                        ),
                    ));
                    let element = self
                        .resolved_identity(collection.element(), exact)?
                        .unwrap_or_default();
                    at.resolved_slots
                        .insert(at.path.len().saturating_sub(1), element.clone());
                    at.members.push((element, None));
                    pending.push((collection.element(), at));
                }
                ValueType::Composite(key) => {
                    if let Some(layout) = self.source_places.get(key) {
                        for component in &layout.places {
                            let mut below = at.clone();
                            let offset = below.path.len();
                            below.path.extend(component.path.iter().cloned());
                            below.bit = !below.optional && component.bit;
                            below.case = !below.optional && component.case;
                            below.optional |= component.optional;
                            below.members.extend(component.members.iter().cloned());
                            below.resolved_slots.extend(
                                component
                                    .slots
                                    .iter()
                                    .map(|(index, identity)| (index + offset, identity.clone())),
                            );
                            places.push(below);
                        }
                    }
                }
                ValueType::Map(map) => {
                    let (min, max) = map
                        .bound()
                        .map_or((0, None), |bound| (bound.minimum(), Some(bound.maximum())));
                    at.path.push(ClockPlaceStep::Slot(
                        filament_checked::construct::clock_collection_shape(
                            false, true, min, max, true,
                        ),
                    ));
                    at.members.push((
                        self.resolved_identity(map.values(), exact)?
                            .unwrap_or_default(),
                        None,
                    ));
                    pending.push((map.values(), at));
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn resolved_bears_clock(&self, mut value_type: &ValueType) -> bool {
        loop {
            match value_type {
                ValueType::Option(inner) => value_type = inner,
                ValueType::Collection(collection) => value_type = collection.element(),
                ValueType::Map(map) => value_type = map.values(),
                ValueType::Composite(key) => return self.source_places.contains_key(key),
                _ => return false,
            }
        }
    }

    fn resolved_identity(
        &self,
        value_type: &ValueType,
        exact: Exact<'_>,
    ) -> Result<Option<String>, Stop> {
        clock_type_identity(
            value_type,
            |key| {
                self.source_places
                    .get(key)
                    .map(|layout| layout.identity.clone())
            },
            exact,
        )
    }

    /// Whether an object of type `object` has the fields of `owner`: the
    /// two are one type or `owner` is an ancestor of `object`.
    pub(crate) fn conforms(&self, object: EffectiveId, owner: EffectiveId) -> bool {
        match (
            self.declarations.types.get(&object),
            self.declarations.types.get(&owner),
        ) {
            (Some(specific), Some(general)) => self.reaches_owner(specific, general),
            _ => false,
        }
    }

    /// The clock place an object of type `object` holds at `path`: one
    /// declared on `object` itself or on one of its ancestors.
    pub(crate) fn clock_place(
        &self,
        object: EffectiveId,
        path: &[ClockPlaceStep],
    ) -> Option<&PackagePlace> {
        self.clock_places()
            .iter()
            .find(|place| place.path == path && self.conforms(object.clone(), place.owner.clone()))
    }

    /// The package record type a written name `T` or `M::T` names, when
    /// exactly one does.
    pub(crate) fn record_named(&self, written: &NameForm) -> Option<&DeclarationKey> {
        let name = match &written.segments[..] {
            [name] => name.as_str(),
            [qualifier, name] if self.alias() == Some(qualifier.as_str()) => name.as_str(),
            _ => return None,
        };
        let mut found = self
            .declarations
            .records
            .iter()
            .filter(|(key, record)| {
                matches!(record, DomainPackageRecord::RecordValueType(_))
                    && key.node.rsplit('/').next() == Some(name)
            })
            .map(|(key, _)| key);
        let key = found.next()?;
        found.next().is_none().then_some(key)
    }

    /// Whether the record literal `written` (`T` or `M::T`) names a record
    /// type of this package that holds a clock: a clock field, or a field of
    /// a record type that holds one.
    pub(crate) fn literal_bears_clock(&self, written: &NameForm) -> bool {
        self.record_named(written)
            .is_some_and(|key| self.type_bears_clock(key, &mut Vec::new()))
    }

    /// The written names `M::T` of this package's record types that hold a
    /// clock, under the model alias.
    pub(crate) fn clock_bearing_record_names(&self) -> Vec<String> {
        let Some(alias) = self.alias() else {
            return Vec::new();
        };
        self.declarations
            .records
            .iter()
            .filter(|(key, record)| {
                matches!(record, DomainPackageRecord::RecordValueType(_))
                    && self.type_bears_clock(key, &mut Vec::new())
            })
            .filter_map(|(key, _)| Some(format!("{alias}::{}", key.node.rsplit('/').next()?)))
            .collect()
    }

    /// The field members `owner` declares, each with its member name.
    fn members_of<'m>(
        &'m self,
        owner: &'m DeclarationKey,
    ) -> impl Iterator<Item = (&'m str, &'m crate::model::domain_package::FieldMemberRecord)> + 'm
    {
        self.declarations
            .records
            .values()
            .filter_map(move |record| {
                let DomainPackageRecord::FieldMember(field) = record else {
                    return None;
                };
                if &field.owner != owner {
                    return None;
                }
                let name =
                    crate::model::intake::member_identity_name(&owner.node, &field.key.node)?;
                Some((name, field))
            })
    }

    /// The clock places of a value of the package record type `key`, each by
    /// its path below the value, in the order [`Self::clock_places`] lists
    /// them.
    pub(crate) fn record_clock_paths(&self, key: &DeclarationKey) -> Vec<Vec<ClockPlaceStep>> {
        use crate::model::domain_package::ValueTypeRef;
        let mut paths = Vec::new();
        let mut pending: Vec<(&DeclarationKey, Vec<ClockPlaceStep>, Vec<&DeclarationKey>)> =
            vec![(key, Vec::new(), vec![key])];
        while let Some((record, prefix, visiting)) = pending.pop() {
            for (name, field) in self.members_of(record) {
                let mut path = prefix.clone();
                path.push(ClockPlaceStep::Field(name.to_owned()));
                let named = crate::model::domain_package::unaliased(&field.value_type, |key| {
                    self.declarations.records.get(key)
                });
                let value_type = match named {
                    Some((resolved, 0)) => resolved,
                    _ => &field.value_type,
                };
                match value_type {
                    ValueTypeRef::Clock => paths.push(path),
                    ValueTypeRef::Package(inner)
                        if matches!(
                            self.declarations.records.get(inner),
                            Some(DomainPackageRecord::RecordValueType(_))
                        ) && !visiting.contains(&inner) =>
                    {
                        let mut visiting = visiting.clone();
                        visiting.push(inner);
                        pending.push((inner, path, visiting));
                    }
                    _ => {}
                }
            }
        }
        paths.sort();
        paths
    }

    /// The object type a required single-valued field `name` of an object
    /// of type `object` refers to: the field's type is a package object
    /// type, so its value is a reference to one object of it (FR-230-AC-10's
    /// `peer`).
    pub(crate) fn referenced_object(&self, object: EffectiveId, name: &str) -> Option<EffectiveId> {
        self.references
            .iter()
            .find(|(owner, field, _)| field == name && self.conforms(object.clone(), owner.clone()))
            .map(|(_, _, target)| target.clone())
    }

    /// Every required single-valued field of a package object type
    /// referring to one: `(owner, field name, target)`.
    fn find_references(&self) -> Vec<(EffectiveId, String, EffectiveId)> {
        use crate::model::domain_package::ValueTypeRef;
        self.declarations
            .records
            .values()
            .filter_map(|record| {
                let DomainPackageRecord::FieldMember(field) = record else {
                    return None;
                };
                let owner = self.object_type_id(&field.owner)?;
                let name =
                    crate::model::intake::member_identity_name(&field.owner.node, &field.key.node)?;
                let single = field.multiplicity.lower == 1
                    && field.multiplicity.upper == Some(1)
                    && field.presence == filament_exact::Presence::Required;
                match &field.value_type {
                    ValueTypeRef::Package(target) if single => {
                        Some((owner, name.to_owned(), self.object_type_id(target)?))
                    }
                    _ => None,
                }
            })
            .collect()
    }

    /// `path` from an object of type `object` split where it leaves the
    /// objects it reaches by reference: the leading reference fields walked,
    /// counted, and the object type the rest of the path starts from.
    pub(crate) fn through_references(
        &self,
        object: EffectiveId,
        path: &[ClockPlaceStep],
    ) -> (usize, EffectiveId) {
        let mut at = object;
        for (walked, step) in path.iter().enumerate() {
            let ClockPlaceStep::Field(name) = step else {
                return (walked, at);
            };
            match self.referenced_object(at.clone(), name) {
                Some(next) => at = next,
                None => return (walked, at),
            }
        }
        (path.len(), at)
    }

    /// The package record type of the value an object of type `object`
    /// holds at `path`: a record field of the object, or of a record below
    /// it.
    pub(crate) fn record_at(
        &self,
        object: EffectiveId,
        path: &[ClockPlaceStep],
    ) -> Option<&DeclarationKey> {
        use crate::model::domain_package::ValueTypeRef;
        let (ClockPlaceStep::Field(first), rest) = path.split_first()? else {
            return None;
        };
        let mut held = self.declarations.records.values().find_map(|record| {
            let DomainPackageRecord::FieldMember(field) = record else {
                return None;
            };
            let owner = self.object_type_id(&field.owner)?;
            let name =
                crate::model::intake::member_identity_name(&field.owner.node, &field.key.node)?;
            (name == first && self.conforms(object.clone(), owner) && single(field))
                .then_some(&field.value_type)
        })?;
        for step in rest {
            let ClockPlaceStep::Field(step) = step else {
                return None;
            };
            let ValueTypeRef::Package(record) = held else {
                return None;
            };
            held = self
                .members_of(record)
                .find(|(name, field)| name == step && single(field))
                .map(|(_, field)| &field.value_type)?;
        }
        match held {
            ValueTypeRef::Package(key)
                if matches!(
                    self.declarations.records.get(key),
                    Some(DomainPackageRecord::RecordValueType(_))
                ) =>
            {
                Some(key)
            }
            _ => None,
        }
    }

    /// Whether the package type `key` holds a clock place.
    fn type_bears_clock<'m>(
        &'m self,
        key: &'m DeclarationKey,
        visiting: &mut Vec<&'m DeclarationKey>,
    ) -> bool {
        let mut walk = ClockWalk {
            model: self,
            visiting,
        };
        match fold(&mut walk, key) {
            Ok(bears) => bears,
            Err(never) => match never {},
        }
    }

    /// The package's `min`/`max` constraints on clocks (FR-230 "Clock
    /// constraints on a type").
    pub(crate) fn clock_bounds(
        &self,
    ) -> impl Iterator<Item = &crate::model::domain_package::ValueBoundRecord> {
        self.declarations
            .records
            .values()
            .filter_map(|record| match record {
                DomainPackageRecord::ValueBound(bound)
                    if bound.target == crate::model::domain_package::ValueTypeRef::Clock =>
                {
                    Some(bound)
                }
                _ => None,
            })
    }

    /// The object type a type name `T` or `M::T` denotes, when exactly one
    /// object type of the package is named `T`.
    pub(crate) fn object_type_named(&self, written: &NameForm) -> Option<EffectiveId> {
        let name = match &written.segments[..] {
            [name] => name.as_str(),
            [qualifier, name] if self.alias() == Some(qualifier.as_str()) => name.as_str(),
            _ => return None,
        };
        let mut found = self
            .object_types()
            .filter(|(key, _)| key.node.rsplit('/').next() == Some(name))
            .map(|(_, id)| id);
        let id = found.next()?;
        found.next().is_none().then_some(id)
    }

    /// Whether every field member of the package named `name` is a clock,
    /// and one is: a read of `.name` through a path whose object type is
    /// not known reads a clock.
    pub(crate) fn names_only_clocks(&self, name: &str) -> bool {
        let mut clock = false;
        for record in self.declarations.records.values() {
            let DomainPackageRecord::FieldMember(field) = record else {
                continue;
            };
            if crate::model::intake::member_identity_name(&field.owner.node, &field.key.node)
                != Some(name)
            {
                continue;
            }
            if !matches!(
                crate::model::domain_package::unaliased(&field.value_type, |key| self
                    .declarations
                    .records
                    .get(key)),
                Some((crate::model::domain_package::ValueTypeRef::Clock, 0))
            ) {
                return false;
            }
            clock = true;
        }
        clock
    }

    /// The clock field `name` an object of type `object` holds: one declared
    /// on `object` itself or on one of its ancestors.
    pub(crate) fn clock_field(&self, object: EffectiveId, name: &str) -> Option<&DeclarationKey> {
        self.clock_place(object, &[ClockPlaceStep::Field(name.to_owned())])
            .map(|place| &place.field)
    }

    /// Whether this package declares the record `key`.
    pub(crate) fn declares(&self, key: &DeclarationKey) -> bool {
        self.declarations.records.contains_key(key)
    }

    /// The key of every declaration record of the package, of any kind.
    pub(crate) fn record_keys(&self) -> impl Iterator<Item = &DeclarationKey> {
        self.declarations.records.keys()
    }

    /// Every population declaration of this package, in ascending
    /// `DeclarationKey` order, with its ordinal in that order and the
    /// `EffectiveId` of its canonical member type (the least declared
    /// member type by `DeclarationKey`): the ordering and canonical member
    /// [`Self::populations_of`] keys a covering population by, and the one
    /// `SourceCheckedGraph::population_domain` names a population by. A
    /// population whose canonical member is not an admitted type is
    /// skipped, keeping its ordinal.
    pub(crate) fn population_domains(
        &self,
    ) -> impl Iterator<Item = (usize, &PopulationRecord, EffectiveId)> {
        self.declarations.population_domains()
    }
}

/// A clause function's FR-094 owner and clause kind: the declaration whose
/// clause it is (the authoring operation member for an authored
/// precondition, the candidate operation member for an effective
/// precondition and a body, the object type for an invariant), and the
/// kind its `clause` binding spells.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelClause {
    /// The declaration whose clause this is.
    pub declaration: DeclarationKey,
    /// The clause kind.
    pub kind: DeclaredClauseKind,
    /// The source declaration path when this clause function belongs to a
    /// source-declared object operation. Retained by checking, never rebuilt
    /// from the function's generated label.
    pub source_declaration: Option<Vec<String>>,
}

/// FR-094's `clause` binding value. No postcondition arm:
/// `DeclaredClauseKind` has none (FR-094-CON-1).
fn clause_spelling(kind: DeclaredClauseKind) -> &'static str {
    match kind {
        DeclaredClauseKind::Precondition => "precondition",
        DeclaredClauseKind::Body => "body",
        DeclaredClauseKind::Invariant => "invariant",
        DeclaredClauseKind::Reward => "reward",
    }
}

/// A model declaration node's content: FSpec's `ModelOwner`, the record's
/// node tag and form, no semantic type, a `null` `declaration` and an empty
/// body. The one definition [`Lowering::model_node`] keys and adds and
/// [`AdmittedModel::model_node_key`] only keys.
pub(crate) fn model_node_content(
    owner: ModelOwner,
    node_tag: NodeTag,
    form: &'static str,
) -> NodeContent {
    NodeContent {
        owner_model: None,
        node_tag,
        semantic_form: form,
        semantic_type: None,
        declaration: None,
        owner: Some(Owner::Model(owner)),
        body: BodyTerm::aggregate(Vec::new()),
    }
}

/// FSpec FR-322 `model_root`: the key of the root node of the selected
/// model package `selection`: package `selection.identity`, path
/// `["model", "model_root"]`, ordinal 0. It is separate from the least root
/// type declaration's key.
///
/// # Errors
///
/// The stop that ends forming the key under `bounds` and `storage`.
pub fn model_root_key(
    selection: &DomainPackageRef,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<NodeKey, Stop> {
    node_path::node_key(
        &selection.identity,
        node_path::model_root_path(bounds)?,
        0,
        bounds,
        storage,
    )
}

/// The content of a `relation`/`population` node (FSpec FR-322 "Population
/// references"): the one definition lowering's population reference and an
/// abstraction relation's population target both key.
pub(crate) fn population_node_content(owner: ModelOwner) -> NodeContent {
    model_node_content(owner, NodeTag::Relation, "population")
}

impl<'a> Lowering<'a> {
    /// Root the nodes FR-496's `operation_effects` rows name, a further
    /// FR-094 reachability root: FSpec FR-322-AC-303's reader refuses a row
    /// whose `declaring` node or effect subject has no node. For each
    /// operation with a row, its declaring owner, the declaring node of each
    /// written field or the written relationship, and each `creates` and
    /// `deletes` subject, whether or not the carrier is emitted
    /// (FR-496-AC-5). A model admitted without a `model` alias (a dispatch
    /// bridge's view) projects rows too; it has no declaration site, so its
    /// nodes take the `generated` fallback location.
    #[implements("FR-496-AC-5")]
    pub(crate) fn operation_effect_nodes(&mut self) -> Result<(), SemanticCheckRefusal> {
        let mut declarations = BTreeMap::new();
        for model in self.models {
            let location = model
                .alias()
                .map_or_else(generated_location, type_declaration);
            let effects = model
                .operation_effect_declarations(self.exact())
                .map_err(super::stopped(&location))?;
            declarations.extend(
                effects
                    .into_iter()
                    .cloned()
                    .map(|declaration| (declaration, location.clone())),
            );
        }
        for (declaration, location) in declarations {
            let key = self.model_node(&declaration, &location)?;
            if !self.occurrences.has(key.clone()) {
                self.record(key, OccurrenceRole::Generated, location)?;
            }
        }
        Ok(())
    }

    /// The `ModelOwner` of `declaration`: its admitted domain package's
    /// identity and its IR node identity.
    pub(super) fn model_owner(
        &self,
        declaration: &DeclarationKey,
        location: &Location,
    ) -> Result<(ModelOwner, &'a AdmittedModel), SemanticCheckRefusal> {
        let models: &'a [AdmittedModel] = self.models;
        let model = models
            .iter()
            .find(|model| model.declarations.selection.identity == declaration.package)
            .ok_or_else(|| fault(location, KeyFault::UnadmittedPackage(declaration.clone())))?;
        let owner = ModelOwner::new(
            model.declarations.selection.identity.clone(),
            declaration.node.clone(),
        )
        .map_err(|_| fault(location, KeyFault::EmptyNode(declaration.clone())))?;
        Ok((owner, model))
    }

    /// The selected model record, tuple value type, event type or payload
    /// variant type (a union) whose model node key is `handle`; `None` when
    /// `handle` is a source composite.
    pub(super) fn model_record_declaration(
        &mut self,
        handle: NodeKey,
        location: &Location,
    ) -> Result<Option<DeclarationKey>, SemanticCheckRefusal> {
        for model in self.models {
            for (declaration, record) in &model.declarations.records {
                let Some((tag, form)) = record_form(record) else {
                    continue;
                };
                if !matches!(
                    record,
                    DomainPackageRecord::RecordValueType(_)
                        | DomainPackageRecord::TupleValueType(_)
                        | DomainPackageRecord::EventType(_)
                        | DomainPackageRecord::Enum(_)
                ) {
                    continue;
                }
                let exact = self.exact();
                let key = model_declaration_key(
                    &declaration.package,
                    tag,
                    form,
                    &declaration.node,
                    exact.bounds(),
                    exact.storage(),
                )
                .map_err(super::stopped(location))?;
                if key == handle {
                    return Ok(Some(declaration.clone()));
                }
            }
        }
        Ok(None)
    }

    /// Lower the payload types of the selected payload-bearing variant type
    /// `declaration` (a union), whose model node is `node` and whose checked
    /// composite is `handle`, and retain the case facts the IR union witness
    /// joins. A `Clock` payload is a clock place and has no data position, so
    /// it lowers no node. The cases keep the canonical byte order of the
    /// checked composite.
    pub(super) fn model_union_payloads(
        &mut self,
        declaration: &DeclarationKey,
        handle: &NodeKey,
        node: &NodeKey,
        alias: &str,
        location: &Location,
    ) -> Result<(), SemanticCheckRefusal> {
        let models: &'a [AdmittedModel] = self.models;
        let Some(model) = models
            .iter()
            .find(|model| model.declarations.selection.identity == declaration.package)
        else {
            return Ok(());
        };
        if !matches!(
            model.declarations.records.get(declaration),
            Some(DomainPackageRecord::Enum(_))
        ) {
            return Ok(());
        }
        let scope: &'a crate::check::Scope = self.scope;
        let exact = self.exact();
        let Some(composite) = scope
            .types()
            .composite(handle, exact.bounds(), exact.storage())
            .map_err(super::stopped(location))?
        else {
            return Err(fault(
                location,
                KeyFault::UnknownDeclaration(declaration.clone()),
            ));
        };
        let filament_semantic_value::declaration::CompositeShape::Union(members) =
            composite.shape()
        else {
            return Ok(());
        };
        let site = type_declaration(alias);
        // One borrowed pass collects this union's variant records by case; a
        // case then reads its authored record without rescanning the model.
        let mut variants: BTreeMap<&str, &crate::model::domain_package::VariantRecord> =
            BTreeMap::new();
        for record in model.declarations.records.values() {
            if let DomainPackageRecord::Variant(variant) = record {
                if &variant.owner == declaration {
                    variants.insert(variant.case.as_str(), variant);
                }
            }
        }
        let mut cases = Vec::with_capacity(members.len());
        for member in members {
            let case = member.identifier();
            let record = variants.get(case).copied().ok_or_else(|| {
                fault(location, KeyFault::MissingUnionVariant(declaration.clone()))
            })?;
            let payload = match union_payload_form(
                record.payload_type.as_ref(),
                member.positions(),
                &model.declarations.records,
            ) {
                Some(UnionPayloadForm::None) => SelectedModelUnionPayload::None,
                Some(UnionPayloadForm::Clock) => SelectedModelUnionPayload::Clock,
                Some(UnionPayloadForm::Data(original_type)) => {
                    let exact = self.exact();
                    let copy = original_type
                        .checked_copy(exact.bounds(), exact.storage())
                        .map_err(super::stopped(location))?;
                    SelectedModelUnionPayload::Data {
                        node: self.type_node(original_type, &site)?,
                        original_type: copy,
                    }
                }
                None => {
                    return Err(fault(
                        location,
                        KeyFault::UnsupportedUnionPayload(record.key.clone()),
                    ));
                }
            };
            cases.push(SelectedModelUnionCase {
                name: case.into(),
                position: record.position,
                original_identity: record.key.node.as_str().into(),
                payload,
            });
        }
        self.graph.select_model_union(
            node.clone(),
            SelectedModelUnion {
                selected_document: model.declarations.selection.identity.as_str().into(),
                cases,
            },
        );
        Ok(())
    }

    /// FR-322: the model declaration node of the object type at the end of
    /// `relationship` opposite `near`, the end a navigation or reachability
    /// from `near` arrives at.
    pub(super) fn destination_type_node(
        &mut self,
        relationship: &DeclarationKey,
        near: EndSide,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let far = match near {
            EndSide::Source => EndSide::Target,
            EndSide::Target => EndSide::Source,
        };
        let object = self
            .scope
            .relationships()
            .end_object(relationship, far)
            .ok_or_else(|| mismatch(location))?;
        self.object_node(object, location)
    }

    /// The model declaration node of `declaration`, recorded in the model
    /// correspondence.
    #[implements("FSpec-FR-451-AC-1")]
    pub(super) fn model_node(
        &mut self,
        declaration: &DeclarationKey,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let (owner, model) = self.model_owner(declaration, location)?;
        let record =
            model.declarations.records.get(declaration).ok_or_else(|| {
                fault(location, KeyFault::UnknownDeclaration(declaration.clone()))
            })?;
        let (tag, form) = record_form(record)
            .ok_or_else(|| fault(location, KeyFault::UnnamedRecordKind(declaration.clone())))?;
        let node_tag = match tag {
            "model" => NodeTag::Model,
            "relation" => NodeTag::Relation,
            _ => {
                return Err(fault(
                    location,
                    KeyFault::UnnamedRecordKind(declaration.clone()),
                ));
            }
        };
        let exact = self.exact();
        let key = if model.alias() == Some("")
            && matches!(record, DomainPackageRecord::ObjectType(_))
        {
            let name = crate::model::intake::type_identity_segment(
                &declaration.package,
                &declaration.node,
            )
            .ok_or_else(|| fault(location, KeyFault::UnknownDeclaration(declaration.clone())))?;
            node_path::source_object_node_key(
                &self.package_name,
                name,
                exact.bounds(),
                exact.storage(),
            )
            .map_err(super::stopped(location))?
        } else {
            model_declaration_key(
                &model.declarations.selection.identity,
                tag,
                form,
                &declaration.node,
                exact.bounds(),
                exact.storage(),
            )
            .map_err(super::stopped(location))?
        };
        if model.alias() == Some("") && matches!(record, DomainPackageRecord::ObjectType(_)) {
            return self.source_object_node(declaration, &key, model, location);
        }
        // External objects can reach one another through retained field and
        // operation types. The keyed declaration and correspondence below
        // mark this object before those types recurse; return the marked node
        // when a self or mutual reference reaches it again.
        if matches!(
            record,
            DomainPackageRecord::ObjectType(_)
                | DomainPackageRecord::RecordValueType(_)
                | DomainPackageRecord::TupleValueType(_)
        ) && self.graph.node(key.clone()).is_some()
        {
            if matches!(record, DomainPackageRecord::RecordValueType(_))
                && self.retained_record_value_nodes.insert(key.clone())
            {
                self.retain_record_value_nodes(&key, declaration, model, location)?;
            }
            return Ok(key);
        }
        // COMPILE GAP: add the keyed content to the graph; `insert_node`
        // mints content keys, so a keyed insert is owned by lowering.rs.
        self.insert_declared_node(
            location,
            key.clone(),
            model_node_content(owner, node_tag, form),
        )?;
        filament_checked::construct::record_correspondence(
            &mut self.correspondence,
            key.clone(),
            declaration.clone(),
        )
        .map_err(|conflict| fault(location, KeyFault::CorrespondenceConflict(conflict)))?;
        if matches!(record, DomainPackageRecord::ObjectType(_)) {
            self.retain_object_value_nodes(&key, declaration, model, location)?;
        } else if matches!(record, DomainPackageRecord::RecordValueType(_)) {
            if self.retained_record_value_nodes.insert(key.clone()) {
                self.retain_record_value_nodes(&key, declaration, model, location)?;
            }
        } else if matches!(record, DomainPackageRecord::TupleValueType(_)) {
            self.retain_tuple_value_nodes(&key, declaration, model, location)?;
        }
        Ok(key)
    }

    /// Retain each external record member's exact checked value type under its
    /// name; the admitted declaration body itself is intentionally empty.
    #[implements("FSpec-FR-451-AC-1", "FR-307-AC-5")]
    fn retain_record_value_nodes(
        &mut self,
        key: &NodeKey,
        declaration: &DeclarationKey,
        model: &AdmittedModel,
        location: &Location,
    ) -> Result<(), SemanticCheckRefusal> {
        let scope: &'a crate::check::Scope = self.scope;
        let exact = self.exact();
        let fields = scope
            .types()
            .composite(key, exact.bounds(), exact.storage())
            .map_err(super::stopped(location))?
            .and_then(|composite| match composite.shape() {
                filament_semantic_value::declaration::CompositeShape::Record(fields) => {
                    Some(fields)
                }
                _ => None,
            })
            .ok_or_else(|| fault(location, KeyFault::UnknownDeclaration(declaration.clone())))?;
        let source_location = selected_model_type_location(model, location);
        for field in fields {
            let type_node = self.type_node(field.value_type(), &source_location)?;
            self.record_selected_model_type(&type_node, &source_location);
            self.source_value_member_nodes
                .insert((key.clone(), field.name().to_owned()), type_node);
        }
        Ok(())
    }

    /// Retain every tuple position's exact checked type under its canonical
    /// decimal position name, so recursive value views can map positions.
    fn retain_tuple_value_nodes(
        &mut self,
        key: &NodeKey,
        declaration: &DeclarationKey,
        model: &AdmittedModel,
        location: &Location,
    ) -> Result<(), SemanticCheckRefusal> {
        let scope: &'a crate::check::Scope = self.scope;
        let exact = self.exact();
        let positions = scope
            .types()
            .composite(key, exact.bounds(), exact.storage())
            .map_err(super::stopped(location))?
            .and_then(|composite| match composite.shape() {
                filament_semantic_value::declaration::CompositeShape::Tuple(positions) => {
                    Some(positions)
                }
                _ => None,
            })
            .ok_or_else(|| fault(location, KeyFault::UnknownDeclaration(declaration.clone())))?;
        let source_location = selected_model_type_location(model, location);
        for (position, value_type) in positions.iter().enumerate() {
            let type_node = self.type_node(value_type, &source_location)?;
            self.record_selected_model_type(&type_node, &source_location);
            self.source_value_member_nodes
                .insert((key.clone(), position.to_string()), type_node);
        }
        Ok(())
    }

    /// Retain the effective members and operation slot types of an external
    /// selected object, whose FR-322 declaration body intentionally stays
    /// empty.
    fn retain_object_value_nodes(
        &mut self,
        key: &NodeKey,
        declaration: &DeclarationKey,
        model: &AdmittedModel,
        location: &Location,
    ) -> Result<(), SemanticCheckRefusal> {
        let effective = model
            .object_type_id(declaration)
            .ok_or_else(|| fault(location, KeyFault::UnknownDeclaration(declaration.clone())))?;
        let attributes = self
            .scope
            .types()
            .attributes(effective.clone())
            .ok_or_else(|| fault(location, KeyFault::UnknownDeclaration(declaration.clone())))?;
        let source_location = selected_model_type_location(model, location);
        for attribute in attributes.iter() {
            let field = attribute.field();
            let value_node = self.type_node(field.value_type(), &source_location)?;
            self.record_selected_model_type(&value_node, &source_location);
            self.source_value_member_nodes
                .insert((key.clone(), field.name().to_owned()), value_node);
        }
        let scope: &'a crate::check::Scope = self.scope;
        for operation in scope.operations().declared_by(effective) {
            for (parameter, value_type) in operation.parameters() {
                let value_node = self.type_node(value_type, &source_location)?;
                self.record_selected_model_type(&value_node, &source_location);
                self.source_parameter_nodes.insert(
                    (key.clone(), operation.name().to_owned(), parameter.clone()),
                    value_node,
                );
            }
            if let Some(value_type) = operation.result() {
                let value_node = self.type_node(value_type, &source_location)?;
                self.record_selected_model_type(&value_node, &source_location);
                self.source_result_nodes
                    .insert((key.clone(), operation.name().to_owned()), value_node);
            }
        }
        Ok(())
    }

    /// Note the model-selection site of one retained member type node. A node
    /// shared by several selections keeps the least site, so lowering order
    /// plays no part. `enclosing_declarations` places the node, and the nodes
    /// only it reaches, at that site when no region, body, measure, state
    /// clause or protocol attempt does.
    pub(super) fn record_selected_model_type(&mut self, key: &NodeKey, location: &Location) {
        self.selected_model_type_sites
            .entry(key.clone())
            .and_modify(|site| {
                if location < site {
                    *site = location.clone();
                }
            })
            .or_insert_with(|| location.clone());
    }

    /// Root one checked object in the unit's source model. The placeholder is
    /// inserted before its field types are lowered so recursive references
    /// resolve to this exact declared node; its body is then replaced with
    /// the checked effective field bindings.
    fn source_object_node(
        &mut self,
        declaration: &DeclarationKey,
        key: &NodeKey,
        model: &AdmittedModel,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        if self.graph.node(key.clone()).is_some() {
            return Ok(key.clone());
        }
        let name =
            crate::model::intake::type_identity_segment(&declaration.package, &declaration.node)
                .ok_or_else(|| {
                    fault(location, KeyFault::UnknownDeclaration(declaration.clone()))
                })?;
        let owner = self
            .source_owners
            .get(name)
            .cloned()
            .unwrap_or_else(|| self.owner.clone());
        let qualified = identifiers([name], location, self.exact())?;
        let content = NodeContent {
            owner_model: None,
            node_tag: NodeTag::Model,
            semantic_form: "object_type",
            semantic_type: Some(NodeRef::from(key.clone())),
            declaration: Some(qualified.clone()),
            owner: Some(Owner::Source(owner)),
            body: BodyTerm::aggregate(Vec::new()),
        };
        self.insert_declared_node(location, key.clone(), content.clone())?;
        filament_checked::construct::record_correspondence(
            &mut self.correspondence,
            key.clone(),
            declaration.clone(),
        )
        .map_err(|conflict| fault(location, KeyFault::CorrespondenceConflict(conflict)))?;
        self.record(key.clone(), OccurrenceRole::Declaration, location.clone())?;

        let effective = model
            .object_type_id(declaration)
            .ok_or_else(|| fault(location, KeyFault::UnknownDeclaration(declaration.clone())))?;
        let fields = self
            .scope
            .types()
            .attributes(effective.clone())
            .ok_or_else(|| fault(location, KeyFault::UnknownDeclaration(declaration.clone())))?;
        // The scope lists an object's own fields before its supertypes'; the
        // body binds the view order of FR-569 (inherited first).
        let object_records = |key: &DeclarationKey| match model.declarations.records.get(key) {
            Some(DomainPackageRecord::ObjectType(object)) => Some(object.supertypes.as_slice()),
            _ => None,
        };
        let owner_chain = source_object_owner_chain(object_records, declaration);
        let place = |attribute: &filament_semantic_value::declaration::EffectiveAttribute<'_>| {
            let owner = model.type_key(attribute.owner())?;
            let position = model.field_position(owner, attribute.field().name())?;
            Some((
                owner_chain.iter().position(|held| *held == owner)?,
                position,
            ))
        };
        let mut ordered = Vec::with_capacity(fields.len());
        for attribute in fields.iter() {
            let at = place(&attribute).ok_or_else(|| {
                fault(location, KeyFault::UnknownDeclaration(declaration.clone()))
            })?;
            ordered.push((at, attribute));
        }
        ordered.sort_by_key(|(at, _)| *at);
        let mut members = Vec::with_capacity(ordered.len());
        for (_, attribute) in ordered {
            let field = attribute.field();
            let target = self.type_node(field.value_type(), location)?;
            let reference = LeafTerm::reference(target);
            let value = match field.presence() {
                filament_exact::Presence::Required => BindingValue::Leaf(reference),
                filament_exact::Presence::Optional => {
                    BindingValue::Aggregate(super::super::node_key::AggregateTerm::new(vec![
                        MemberTerm::binding("optional", BindingValue::Leaf(reference)),
                    ]))
                }
            };
            members.push(MemberTerm::binding(field.name(), value));
        }
        self.graph.replace_declared_node(
            key.clone(),
            NodeContent {
                body: BodyTerm::aggregate(members),
                ..content
            },
        );
        // FR-569-AC-16 to AC-18: a data parameter of an operation the object
        // declares is a member entry with its type's node.
        let scope: &'a crate::check::Scope = self.scope;
        for operation in scope.operations().declared_by(effective.clone()) {
            for (parameter, value_type) in operation.parameters() {
                let node = self.type_node(value_type, location)?;
                self.record(node.clone(), OccurrenceRole::Generated, location.clone())?;
                self.source_parameter_nodes.insert(
                    (key.clone(), operation.name().to_owned(), parameter.clone()),
                    node,
                );
            }
            if let Some(value_type) = operation.result() {
                let node = self.type_node(value_type, location)?;
                self.record(node.clone(), OccurrenceRole::Generated, location.clone())?;
                self.source_result_nodes
                    .insert((key.clone(), operation.name().to_owned()), node);
            }
        }
        Ok(key.clone())
    }

    /// FR-322 "Population references": the `relation`/`population` node of
    /// the population `declaration`, keyed by its declaration key alone (no
    /// member type, no maximum, no clause). Every read of one population
    /// lowers to this one node.
    #[implements("FR-391-AC-6", "FR-569-AC-11", "FR-531-AC-65", "FSpec-FR-322-AC-51")]
    pub(super) fn population_reference_node(
        &mut self,
        declaration: &DeclarationKey,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let (owner, model) = self.model_owner(declaration, location)?;
        if model.alias() == Some("") {
            // FR-322 "Population reference" (item 4): a source-declared
            // population is one declared `relation`/`population` node
            // carrying the unit's `SourceOwner`, not a model-owned node.
            let unknown = || fault(location, KeyFault::UnknownDeclaration(declaration.clone()));
            let segment = crate::model::intake::type_identity_segment(
                &declaration.package,
                &declaration.node,
            )
            .ok_or_else(unknown)?;
            let exact = self.exact();
            if !filament_exact::is_identifier(segment, exact.bounds(), exact.storage())
                .map_err(super::stopped(location))?
            {
                return Err(unknown());
            }
            let name = filament_exact::Identifier::construct(
                segment.to_owned(),
                exact.bounds(),
                exact.storage(),
            )
            .map_err(super::stopped(location))?;
            let node = self.insert_ref(
                location,
                NodeTag::Relation,
                "population",
                None,
                Some(vec![name.clone()]),
                BodyTerm::aggregate(Vec::new()),
            )?;
            let key = super::require_admitted(node, location)?;
            if self
                .occurrences
                .first_origin(&key, OccurrenceRole::Declaration, |_| true)
                .is_none()
            {
                self.record(
                    key.clone(),
                    OccurrenceRole::Declaration,
                    type_declaration(name.as_str()),
                )?;
            }
            return Ok(key);
        }
        let exact = self.exact();
        let key = model_declaration_key(
            &model.declarations.selection.identity,
            "relation",
            "population",
            &declaration.node,
            exact.bounds(),
            exact.storage(),
        )
        .map_err(super::stopped(location))?;
        self.insert_declared_node(location, key, population_node_content(owner))
    }

    /// The model declaration node of the variant type `variant` and one
    /// `enum_value` node per case (FR-360 item 12), each keyed over the
    /// type's node and the exact case name, any non-empty name kept as
    /// written. Returns the type's node key.
    pub(super) fn variant_type_nodes(
        &mut self,
        variant: &VariantTypeDeclaration,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let declaration = self.model_node(variant.declaration(), location)?;
        let model = self
            .models
            .iter()
            .find(|model| model.declarations.selection.identity == variant.declaration().package)
            .ok_or_else(|| {
                fault(
                    location,
                    KeyFault::UnadmittedPackage(variant.declaration().clone()),
                )
            })?;
        let selected_document: Box<str> = model.declarations.selection.identity.as_str().into();
        let enum_original_identity: Box<str> = variant.declaration().node.as_str().into();
        let member_original_identities: Vec<Box<str>> = variant
            .members()
            .iter()
            .map(|member| {
                model
                    .variant_member_original_identity(variant.declaration(), member.case())
                    .map(Into::into)
            })
            .collect::<Option<_>>()
            .ok_or_else(|| {
                fault(
                    location,
                    KeyFault::UnadmittedPackage(variant.declaration().clone()),
                )
            })?;
        self.graph.select_model_enum_declaration(
            declaration.clone(),
            SelectedModelEnumDeclaration {
                selected_document: selected_document.clone(),
                original_identity: enum_original_identity.clone(),
                shape: variant.shape(),
            },
        );
        for (member, member_original_identity) in
            variant.members().iter().zip(member_original_identities)
        {
            let member_key = self.enum_member_node(location, declaration.clone(), member)?;
            self.graph.select_model_enum_member(
                member_key,
                SelectedModelEnumMember {
                    declaration_key: declaration.clone(),
                    selected_document: selected_document.clone(),
                    enum_original_identity: enum_original_identity.clone(),
                    member_original_identity,
                    case: member.case().into(),
                    variant: member.variant(),
                },
            );
        }
        Ok(declaration)
    }

    /// Key every relationship declaration selected by this unit. Unlike an
    /// object type, a relationship is named only by a frame that modifies
    /// it, so it must be rooted explicitly for the checked package to carry
    /// the model graph's relation nodes into emission.
    pub(crate) fn relationship_nodes(
        &mut self,
        locations: &BTreeMap<String, Location>,
    ) -> Result<(), SemanticCheckRefusal> {
        // A package selected under several aliases roots each relationship
        // once, at its first alias's declaration site (FR-480 "Selections
        // and imports").
        let mut rooted = BTreeSet::new();
        let mut declarations = Vec::new();
        for model in self.models {
            if model.alias() == Some("") {
                for (declaration, _) in model.object_types() {
                    if rooted.insert(declaration.clone()) {
                        let name = crate::model::intake::type_identity_segment(
                            &declaration.package,
                            &declaration.node,
                        )
                        .ok_or_else(|| {
                            fault(
                                &generated_location(),
                                KeyFault::UnknownDeclaration(declaration.clone()),
                            )
                        })?;
                        declarations.push((declaration.clone(), type_declaration(name)));
                    }
                }
                continue;
            }
            let Some(location) = model.alias.as_ref().and_then(|alias| locations.get(alias)) else {
                continue;
            };
            for declaration in model.relationship_declarations() {
                if rooted.insert(declaration.clone()) {
                    declarations.push((declaration.clone(), location.clone()));
                }
            }
        }
        for (declaration, location) in declarations {
            let key = self.model_node(&declaration, &location)?;
            // A relationship has no checked value or frame occurrence to
            // anchor it. Record its generated model root at the selected
            // model declaration span so emission can resolve provenance.
            self.record(key, OccurrenceRole::Generated, location)?;
        }
        Ok(())
    }

    /// Root every checked payload-free variant of a selected model, including
    /// declarations no function reads. The same canonical lowering supplies
    /// both the declaration and its real case nodes.
    pub(crate) fn selected_enum_nodes(
        &mut self,
        locations: &BTreeMap<String, Location>,
    ) -> Result<(), SemanticCheckRefusal> {
        let mut rooted = BTreeSet::new();
        let mut declarations = Vec::new();
        for model in self.models {
            let Some(location) = model.alias.as_ref().and_then(|alias| locations.get(alias)) else {
                continue;
            };
            for variant in self.scope.variant_types() {
                if variant.declaration().package == model.declarations.selection.identity
                    && rooted.insert(variant.declaration().clone())
                {
                    declarations.push((variant.clone(), location.clone()));
                }
            }
        }
        for (variant, location) in declarations {
            let key = self.variant_type_nodes(&variant, &location)?;
            self.record(key, OccurrenceRole::Generated, location)?;
        }
        Ok(())
    }

    /// Root every ordinary object in a source-selected domain document.
    pub(crate) fn selected_object_nodes(
        &mut self,
        locations: &BTreeMap<String, Location>,
    ) -> Result<(), SemanticCheckRefusal> {
        let mut rooted = BTreeSet::new();
        let mut declarations = Vec::new();
        for model in self.models {
            let Some(location) = model.alias.as_ref().and_then(|alias| locations.get(alias)) else {
                continue;
            };
            for (declaration, _) in model.object_types() {
                let ordinary = matches!(
                    model.declarations.records.get(declaration),
                    Some(DomainPackageRecord::ObjectType(object))
                        if object.interface_features.is_none()
                );
                if ordinary && rooted.insert(declaration) {
                    declarations.push((declaration.clone(), location.clone()));
                }
            }
        }
        for (declaration, location) in declarations {
            let key = self.model_node(&declaration, &location)?;
            if !self
                .graph
                .node(key.clone())
                .is_some_and(|node| matches!(node.owner(), Some(Owner::Source(_))))
            {
                self.record(key, OccurrenceRole::Generated, location)?;
            }
        }
        Ok(())
    }

    /// The model node of the object type `T` a `Reference<T>` names.
    pub(super) fn object_node(
        &mut self,
        target: EffectiveId,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let declaration = self.declaration_key_of(target, location)?;
        self.model_node(&declaration, location)
    }

    /// The `DeclarationKey` `target` names in its admitted domain package
    /// (FR-104 "Requirements", SR-736 FND-008): its own `Ord` (`package`,
    /// then `node`, each as UTF-8 bytes) is the ascending order a frame
    /// occurrence's ordinal follows, independent of clause or source order.
    pub(super) fn declaration_key_of(
        &self,
        target: EffectiveId,
        location: &Location,
    ) -> Result<DeclarationKey, SemanticCheckRefusal> {
        self.models
            .iter()
            .find_map(|model| model.declarations.types.get(&target))
            .cloned()
            .ok_or_else(|| fault(location, KeyFault::UnknownEffectiveId(target)))
    }

    /// The model node of the object type a `Reference<T>`-typed value
    /// names, for a model row's member (FR-093).
    pub(super) fn referenced_object(
        &mut self,
        value_type: &ValueType,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        match value_type {
            ValueType::Reference(target) => self.object_node(target.clone(), location),
            ValueType::Option(payload) => match payload.payload() {
                ValueType::Reference(target) => self.object_node(target.clone(), location),
                _ => Err(mismatch(location)),
            },
            ValueType::Collection(collection) => match collection.element() {
                ValueType::Reference(target) => self.object_node(target.clone(), location),
                _ => Err(mismatch(location)),
            },
            _ => Err(mismatch(location)),
        }
    }

    /// `Reference<T>`: `composite_type`/`reference` over `T`'s model node.
    pub(super) fn reference_type(
        &mut self,
        target: EffectiveId,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let exact = self.exact();
        let clock =
            crate::model::clock_reference::clock_reference_target(exact.bounds(), exact.storage())
                .map_err(super::stopped(location))?;
        if target == clock {
            return self.scalar("clock_reference", location);
        }
        let object = self.object_node(target, location)?;
        self.insert(
            location,
            NodeTag::CompositeType,
            "reference",
            None,
            None,
            BodyTerm::aggregate(vec![MemberTerm::reference(object)]),
        )
    }

    /// `Population<T>[N]`: `bounded_domain`/`model_population` over the
    /// `Set<Reference<T>>` node, binding `max` = `N`. `Population<T>` with
    /// no maximum is the same `model_population` node with no `max`
    /// member (FR-334), so it is distinct from a bare unbounded
    /// `Set<Reference<T>>` and from every bounded population.
    pub(super) fn population_type(
        &mut self,
        target: EffectiveId,
        maximum: Option<u64>,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let reference = self.reference_type(target, location)?;
        let set = self.insert(
            location,
            NodeTag::CompositeType,
            "set",
            None,
            None,
            BodyTerm::aggregate(vec![MemberTerm::reference(reference)]),
        )?;
        let bindings = match maximum {
            Some(maximum) => vec![(
                "max",
                self.integer_literal(Integer::from(maximum), location)?,
            )],
            None => Vec::new(),
        };
        let node = self.bounded("model_population", set, bindings, location)?;
        let node = require_admitted(node, location)?;
        self.population_nodes.insert(node.clone());
        Ok(node)
    }

    /// Retain the exact checked population identities for one claim site.
    #[implements(
        "FR-380-AC-6",
        "FSpec-FR-322-AC-676",
        "FSpec-FR-322-AC-677",
        "FSpec-FR-322-AC-682",
        "FSpec-FR-322-AC-683"
    )]
    pub(super) fn clause_population_domains(
        &mut self,
        location: &Location,
        claim_record: usize,
        census: bool,
        domains: impl IntoIterator<Item = PopulationDomain>,
        census_domains: Option<Vec<PopulationDomain>>,
    ) -> Result<(), SemanticCheckRefusal> {
        let domains: Vec<_> = domains.into_iter().collect();
        let census_domains = census.then(|| census_domains.unwrap_or_else(|| domains.clone()));
        let all_domains = domains
            .iter()
            .chain(census_domains.iter().flatten())
            .cloned()
            .collect::<BTreeSet<_>>();
        let mut drafts = BTreeMap::new();
        let mut declarations = BTreeMap::new();
        for domain in all_domains {
            let object = domain.object();
            let member = &object;
            let ordinal = domain.ordinal();
            // A package selected under several aliases declares each
            // population once: its first alias stands for it.
            let mut packages = BTreeSet::new();
            let mut entries = self
                .models
                .iter()
                .filter(|model| packages.insert(model.declarations.selection.identity.as_str()))
                .flat_map(|model| {
                    model
                        .population_domains()
                        .filter_map(move |(held, population, canonical)| {
                            (held == ordinal && &canonical == member).then(|| {
                                (
                                    population.key.clone(),
                                    model.population_bound(&population.key).cloned(),
                                )
                            })
                        })
                });
            let Some((declaration, authored)) = entries.next() else {
                return Err(fault(location, KeyFault::UnresolvedDraft));
            };
            if entries.next().is_some()
                || authored.as_ref().map(|bound| bound.maximum) != domain.maximum()
            {
                return Err(fault(location, KeyFault::UnresolvedDraft));
            }
            declarations.insert(domain.clone(), declaration.clone());
            if drafts.contains_key(&declaration) {
                continue;
            }
            let bound = authored
                .map(|bound| {
                    self.bounded_population(&bound, object, location)
                        .map(|node| (bound.label, bound.maximum, node))
                })
                .transpose()?;
            drafts.insert(
                declaration.clone(),
                super::super::ClausePopulationDraft { declaration, bound },
            );
        }
        let select = |domains: &[PopulationDomain]| {
            let mut selected = BTreeMap::new();
            for domain in domains {
                let declaration = declarations
                    .get(domain)
                    .ok_or_else(|| fault(location, KeyFault::UnresolvedDraft))?;
                let draft = drafts
                    .get(declaration)
                    .ok_or_else(|| fault(location, KeyFault::UnresolvedDraft))?;
                selected
                    .entry(declaration.clone())
                    .or_insert_with(|| draft.clone());
            }
            Ok::<_, SemanticCheckRefusal>(selected.into_values().collect::<Vec<_>>())
        };
        let mut populations = select(&domains)?;
        populations.sort_by(|left, right| {
            left.bound
                .as_ref()
                .map(|(label, _, _)| label)
                .cmp(&right.bound.as_ref().map(|(label, _, _)| label))
        });
        let mut census_populations = census_domains.as_deref().map(select).transpose()?;
        if let Some(populations) = &mut census_populations {
            populations.sort_by(|left, right| {
                left.bound
                    .as_ref()
                    .map(|(label, _, _)| label)
                    .cmp(&right.bound.as_ref().map(|(label, _, _)| label))
            });
        }
        self.clause_populations.insert(
            location.clone(),
            super::super::ClausePopulationAuthority {
                claim_record,
                census,
                domains: populations,
                census_domains: census_populations,
            },
        );
        Ok(())
    }

    /// FR-380 "The population node": the `Population<E>[N]` node of the
    /// authored `bound`, `E` the near end's type of the reachability that
    /// walks it, with the one `Type` occurrence of the bound's `[N]` this
    /// node holds for that bound (once, however many reachabilities share
    /// it). A clause can also link the same node through its checked census.
    pub(super) fn bounded_population(
        &mut self,
        bound: &AuthoredBound,
        near: EffectiveId,
        reachability: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let site = type_declaration(&bound_origin(&bound.label));
        let node = self.population_type(near, Some(bound.maximum), reachability)?;
        if self.bound_sites.insert((bound.label.clone(), node.clone())) {
            self.record(node.clone(), OccurrenceRole::Type, site)?;
        }
        Ok(node)
    }

    /// A quantity's type node: a declared unit's nominal node, or a
    /// compound unit's `scalar_type`/`compound_unit` node. Either way the
    /// graph then holds every unit and dimension node the type names.
    pub(super) fn quantity_type(
        &mut self,
        unit: UnitId,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        match unit.domain() {
            UnitDomain::Declared => {
                let key = unit
                    .declared_key()
                    .cloned()
                    .ok_or_else(|| fault(location, KeyFault::UnheldUnit(unit.clone())))?;
                self.unit_nodes(key.clone(), location)?;
                Ok(key)
            }
            UnitDomain::Compound => {
                let exact = self.exact();
                let terms: Vec<(NodeKey, Integer)> = match self.units.get(unit.clone()) {
                    Some(QuantityUnit::Compound(compound)) => {
                        let mut terms = Vec::new();
                        for (root, exponent) in compound.terms() {
                            let exponent =
                                exact.copy(exponent).map_err(super::stopped(location))?;
                            terms.push((root.clone(), exponent));
                        }
                        terms
                    }
                    Some(QuantityUnit::Declared(_)) | None => {
                        return Err(fault(location, KeyFault::UnheldUnit(unit)));
                    }
                };
                let mut members = Vec::with_capacity(terms.len());
                for (root, exponent) in terms {
                    self.unit_nodes(root.clone(), location)?;
                    let exponent = self.integer_literal(exponent, location)?;
                    members.push(MemberTerm::Group(GroupTerm::new(vec![
                        GroupMember::Binding(Binding::new("unit", LeafTerm::reference(root))),
                        GroupMember::Binding(Binding::new("exponent", exponent)),
                    ])));
                }
                self.insert(
                    location,
                    NodeTag::ScalarType,
                    "compound_unit",
                    None,
                    None,
                    BodyTerm::aggregate(members),
                )
            }
        }
    }

    /// FR-094: model type references root their declared units independently
    /// of expression reachability. Aliases and container declarations remain
    /// in the admitted record table, so each direct reference is inspected once.
    pub(in crate::check) fn model_type_unit_nodes(
        &mut self,
        declared: &BTreeMap<String, UnitId>,
    ) -> Result<(), SemanticCheckRefusal> {
        use crate::model::domain_package::{ScalarValueDomain, ValueTypeRef};

        for model in self.models {
            // A type of the package names a unit the compiling unit declares,
            // or else a unit the package's own document declares
            // (FR-505-AC-7, AC-9).
            let location = type_declaration(
                model
                    .alias
                    .as_deref()
                    .unwrap_or(&model.declarations.selection.identity),
            );
            let exact =
                crate::check::exact_ops::Exact::new(self.exec.bounds(), self.exec.storage());
            let units = crate::check::check::package_unit_ids(declared, model, exact)
                .map_err(|stop| crate::check::stage_exec::stop_refusal(&location, &stop))?;
            for (key, record) in &model.declarations.records {
                let mut references = Vec::new();
                let scalar_unit = match record {
                    DomainPackageRecord::FieldMember(field) => {
                        references.push(&field.value_type);
                        None
                    }
                    DomainPackageRecord::TuplePosition(position) => {
                        references.push(&position.value_type);
                        None
                    }
                    DomainPackageRecord::Variant(variant) => {
                        references.extend(variant.payload_type.as_ref());
                        None
                    }
                    DomainPackageRecord::SequenceType(sequence) => {
                        references.push(&sequence.items);
                        None
                    }
                    DomainPackageRecord::OptionType(option) => {
                        references.push(&option.inner);
                        None
                    }
                    DomainPackageRecord::MapType(map) => {
                        references.push(&map.keys);
                        references.push(&map.values);
                        None
                    }
                    DomainPackageRecord::AliasType(alias) => {
                        references.push(&alias.target);
                        None
                    }
                    DomainPackageRecord::OperationMember(operation) => {
                        references.extend(operation.parameters.iter().map(|p| &p.value_type));
                        references.extend(operation.result.iter().map(|r| &r.value_type));
                        None
                    }
                    DomainPackageRecord::ScalarType(scalar) => match &scalar.domain {
                        ScalarValueDomain::Rational { unit, .. } => unit.as_deref(),
                        ScalarValueDomain::Integer { .. }
                        | ScalarValueDomain::Text(_)
                        | ScalarValueDomain::UncheckedText { .. }
                        | ScalarValueDomain::Decimal(_)
                        | ScalarValueDomain::Native(_) => None,
                    },
                    DomainPackageRecord::Enum(_)
                    | DomainPackageRecord::ObjectType(_)
                    | DomainPackageRecord::RecordValueType(_)
                    | DomainPackageRecord::TupleValueType(_)
                    | DomainPackageRecord::EventType(_)
                    | DomainPackageRecord::StateMachine(_)
                    | DomainPackageRecord::Process(_)
                    | DomainPackageRecord::Clause(_)
                    | DomainPackageRecord::Namespace(_)
                    | DomainPackageRecord::PersistenceInterface(_)
                    | DomainPackageRecord::ValueBound(_)
                    | DomainPackageRecord::Component(_)
                    | DomainPackageRecord::Endpoint(_)
                    | DomainPackageRecord::Relationship(_)
                    | DomainPackageRecord::Allocation(_)
                    | DomainPackageRecord::Population(_) => None,
                };
                let names = references
                    .into_iter()
                    .filter_map(|reference| match reference {
                        ValueTypeRef::Unit(name) => Some(name.as_str()),
                        ValueTypeRef::Clock
                        | ValueTypeRef::Native(_)
                        | ValueTypeRef::Package(_)
                        | ValueTypeRef::Resolved(_) => None,
                    });
                for name in names.chain(scalar_unit) {
                    let unit = units.get(name).ok_or_else(|| {
                        fault(&location, KeyFault::UnknownDeclaration(key.clone()))
                    })?;
                    self.quantity_type(unit.clone(), &location)?;
                }
            }
        }
        Ok(())
    }

    /// A bounded nominal quantity retaining its inclusive magnitude interval.
    pub(super) fn bounded_quantity_type(
        &mut self,
        bounded: &BoundedQuantityType,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let (Some(min), Some(max)) = (bounded.min(), bounded.max()) else {
            return Err(refuse(
                location,
                CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch),
            ));
        };
        let inverted = self
            .exact()
            .rational_less(max.magnitude(), min.magnitude())
            .map_err(super::stopped(location))?;
        if bounded.unit().domain() != UnitDomain::Declared || inverted {
            return Err(refuse(
                location,
                CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch),
            ));
        }
        let unit = self.quantity_type(bounded.unit().clone(), location)?;
        let min = self.rational_literal(min.magnitude(), location)?;
        let max = self.rational_literal(max.magnitude(), location)?;
        self.insert(
            location,
            NodeTag::ScalarType,
            "bounded_quantity",
            None,
            None,
            BodyTerm::aggregate(vec![
                MemberTerm::bound("unit", LeafTerm::reference(unit)),
                MemberTerm::bound("min", min),
                MemberTerm::bound("max", max),
            ]),
        )
    }

    /// A `Quantity<u, C>` type node with its exact carrier and rounding
    /// identity (FSpec FR-322-AC-301).
    pub(super) fn carried_quantity_type(
        &mut self,
        carried: &CarriedQuantityType,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let unit = self.quantity_type(carried.unit().clone(), location)?;
        let exact = self.exact();
        let (bounds, storage) = (exact.bounds(), exact.storage());
        let carrier_type = match carried.carrier() {
            QuantityCarrier::Decimal(decimal) => decimal
                .checked_copy(bounds, storage)
                .map(ValueType::Decimal),
            QuantityCarrier::Integer { domain, .. } => {
                domain.checked_copy(bounds, storage).map(ValueType::Int)
            }
            QuantityCarrier::Rational(domain) => domain
                .checked_copy(bounds, storage)
                .map(ValueType::Rational),
        }
        .map_err(super::stopped(location))?;
        let carrier = self.type_node(&carrier_type, location)?;
        let rounding_mode = match carried.carrier() {
            QuantityCarrier::Decimal(decimal) => decimal.rounding(),
            QuantityCarrier::Integer { rounding, .. } => *rounding,
            QuantityCarrier::Rational(_) => filament_exact::RoundingMode::Exact,
        };
        let rounding = self.text_literal(rounding_mode.as_str(), location)?;
        self.insert(
            location,
            NodeTag::ScalarType,
            "carried_quantity",
            None,
            None,
            BodyTerm::aggregate(vec![
                MemberTerm::bound("unit", LeafTerm::reference(unit)),
                MemberTerm::bound("carrier", LeafTerm::reference(carrier)),
                MemberTerm::bound("rounding", rounding),
            ]),
        )
    }

    /// FR-094, FR-092 rule 1: add the declared unit node `unit` to the
    /// graph, and every node it names: its dimension, that dimension's base
    /// dimensions and its target units. Each is built from the admitted node
    /// the unit table holds for it, as FSpec's `scalar_type`/`unit` or
    /// `scalar_type`/`dimension` node: its qualified name as its
    /// `declaration`, with a `declaration` occurrence at that declared name,
    /// an empty body, and a unit typed by its dimension. A node already in the graph
    /// is left as it is. The walk is a heap work list, bounded by the unit
    /// table's size.
    pub(super) fn unit_nodes(
        &mut self,
        unit: NodeKey,
        location: &Location,
    ) -> Result<(), SemanticCheckRefusal> {
        let mut pending = vec![unit];
        while let Some(key) = pending.pop() {
            let Some(held) = self.units.nominal_node(&key) else {
                return Err(fault(location, KeyFault::UnheldNominal(key)));
            };
            let exact = self.exact();
            let node = held
                .checked_copy(exact.bounds(), exact.storage())
                .map_err(super::stopped(location))?;
            if let Some(held) = self.graph.nodes.get(&key) {
                let form = match node.form {
                    NominalUnitForm::Unit { .. } => "unit",
                    NominalUnitForm::Dimension { .. } => "dimension",
                };
                if held.content.node_tag == NodeTag::ScalarType
                    && held.content.semantic_form == form
                {
                    continue;
                }
                return Err(fault(location, KeyFault::NominalKeyClash(key)));
            }
            let NominalDeclaration {
                qualified_declaration: qualified,
                ..
            } = node.declaration;
            let (kind, semantic_form, semantic_type, payload) = match node.form {
                NominalUnitForm::Unit {
                    dimension,
                    target,
                    scale,
                    offset,
                } => {
                    pending.push(dimension.clone());
                    pending.extend(target.clone());
                    let payload = UnitPayload::new(dimension.clone(), target, scale, offset);
                    (
                        QuantityKind::Unit,
                        "unit",
                        Some(dimension),
                        NominalPayload::Unit(Box::new(payload)),
                    )
                }
                NominalUnitForm::Dimension { base, terms } => {
                    pending.extend(terms.iter().map(|(base, _)| base.clone()));
                    (
                        QuantityKind::Dimension,
                        "dimension",
                        None,
                        NominalPayload::Dimension(if base {
                            DimensionPayload::new(terms)
                        } else {
                            DimensionPayload::new_derived(terms)
                        }),
                    )
                }
            };
            let site = type_declaration(&quantity_origin(kind, &qualified.join(".")));
            // FR-322: a node an admitted domain package declares carries that
            // package's `ModelOwner` and no `declaration`; a node this unit
            // declares carries its name as its `declaration` and its
            // `SourceOwner`. The unit table holds no other node.
            let (declaration, owner, model_alias) = if key.package() == self.package_name {
                let declaration_name = qualified.join(".");
                (
                    Some(identifiers(
                        qualified.iter().map(String::as_str),
                        &site,
                        self.exact(),
                    )?),
                    Owner::Source(
                        self.source_owners
                            .get(&declaration_name)
                            .cloned()
                            .unwrap_or_else(|| self.owner.clone()),
                    ),
                    None,
                )
            } else {
                let (owner, alias) = self
                    .foreign_nominal_owner(&key)
                    .map_err(super::stopped(location))?
                    .ok_or_else(|| fault(location, KeyFault::UnheldNominal(key.clone())))?;
                (None, Owner::Model(owner), Some(alias))
            };
            let inserted = self.insert_nominal(
                &site,
                key.clone(),
                NodeContent {
                    owner_model: None,
                    node_tag: NodeTag::ScalarType,
                    semantic_form,
                    semantic_type: semantic_type.map(Into::into),
                    declaration,
                    owner: Some(owner),
                    body: BodyTerm::aggregate(Vec::new()),
                },
                Some(payload),
            )?;
            if inserted {
                match model_alias {
                    // A model-owned node has no declaration of its own: root
                    // it at the `model` declaration that selects its package,
                    // as a model record is.
                    Some(alias) => {
                        self.record(key, OccurrenceRole::Generated, type_declaration(&alias))?;
                    }
                    None => self.record(key, OccurrenceRole::Declaration, site)?,
                }
            }
        }
        Ok(())
    }

    /// FR-910: retain every source-owned dimension and unit node, including
    /// declarations no model type or function references.
    pub(in crate::check) fn declared_nominal_nodes(
        &mut self,
        keys: &[NodeKey],
    ) -> Result<(), SemanticCheckRefusal> {
        for key in keys {
            let Some(nominal) = self.units.nominal_node(key) else {
                continue;
            };
            let kind = match &nominal.form {
                NominalUnitForm::Dimension { .. } => QuantityKind::Dimension,
                NominalUnitForm::Unit { .. } => QuantityKind::Unit,
            };
            let name = nominal.declaration.qualified_declaration.join(".");
            let location = type_declaration(&quantity_origin(kind, &name));
            self.unit_nodes(key.clone(), &location)?;
        }
        Ok(())
    }

    /// The `ModelOwner` of the dimension or unit node `key` an admitted
    /// domain package declares: the package's identity and the node's IR
    /// node identity.
    /// The selecting model alias comes with it, the declaration its
    /// `generated` occurrence is rooted at.
    fn foreign_nominal_owner(&self, key: &NodeKey) -> Result<Option<(ModelOwner, String)>, Stop> {
        let exact = self.exact();
        for model in self.models {
            let Some(node) = Self::foreign_nominal_node(model, key, exact)? else {
                continue;
            };
            let Ok(owner) = ModelOwner::new(model.declarations.selection.identity.clone(), node)
            else {
                continue;
            };
            let Some(alias) = model.alias() else {
                continue;
            };
            return Ok(Some((owner, alias.to_owned())));
        }
        Ok(None)
    }

    /// The IR node identity of the dimension or unit `model` declares whose
    /// node key is `key`: its dimensions first, then its units.
    fn foreign_nominal_node(
        model: &AdmittedModel,
        key: &NodeKey,
        exact: Exact<'_>,
    ) -> Result<Option<String>, Stop> {
        for dimension in &model.dimensions {
            let held = crate::check::assemble::package_dimension(
                model,
                dimension,
                &mut Vec::new(),
                exact,
            )?;
            if let Some((dimension_key, _, _)) = held {
                if &dimension_key == key {
                    return Ok(Some(dimension.key.node.clone()));
                }
            }
        }
        for unit in &model.units {
            if crate::check::assemble::package_unit_key(model, unit, exact)?.as_ref() == Some(key) {
                return Ok(Some(unit.key.node.clone()));
            }
        }
        Ok(None)
    }

    /// FR-094 "Dimension equivalence", FR-322-AC-118: one
    /// `scalar_type`/`dimension_equivalence` node per admitted equivalence,
    /// in source order: self-typed, no `declaration`, the unit's source
    /// owner, a body referencing its two dimension nodes in ascending key
    /// order, its `root_scale` in the nominal payload, and one `anchor`
    /// occurrence whose ordinal is the declaration's index in source order. The two
    /// dimension nodes it depends on are built as a declared unit's are.
    pub(crate) fn dimension_equivalence_nodes(
        &mut self,
        equivalences: &[DimensionEquivalence],
    ) -> Result<(), SemanticCheckRefusal> {
        for (index, equivalence) in equivalences.iter().enumerate() {
            let site = type_declaration(&equivalence_origin(index));
            for dimension in &equivalence.dimensions {
                // A model-owned dimension is no node of this unit's table:
                // its own model emits it.
                if self.units.nominal_node(dimension).is_some() {
                    self.unit_nodes(dimension.clone(), &site)?;
                }
            }
            let key = equivalence.key.clone();
            let root_scale = self
                .exact()
                .copy_rational(&equivalence.root_scale)
                .map_err(super::stopped(&site))?;
            let inserted = self.insert_nominal(
                &site,
                key.clone(),
                NodeContent {
                    owner_model: None,
                    node_tag: NodeTag::ScalarType,
                    semantic_form: "dimension_equivalence",
                    semantic_type: Some(NodeRef::Admitted(key.clone())),
                    declaration: None,
                    owner: Some(Owner::Source(equivalence.owner.clone())),
                    body: BodyTerm::aggregate(
                        equivalence
                            .dimensions
                            .iter()
                            .cloned()
                            .map(|dimension| {
                                MemberTerm::reference_node(NodeRef::Admitted(dimension))
                            })
                            .collect(),
                    ),
                },
                Some(NominalPayload::DimensionEquivalence(
                    DimensionEquivalencePayload::new(equivalence.dimensions.clone(), root_scale),
                )),
            )?;
            if inserted {
                // FR-322: the anchor's ordinal is the declaration's index
                // among the source's equivalence declarations.
                let ordinal = u64::try_from(index).unwrap_or(u64::MAX);
                self.record_at(key, OccurrenceRole::Anchor, ordinal, site.clone())?;
            }
        }
        Ok(())
    }

    /// A clause function's `ModelOwner` and trailing `clause` binding.
    pub(super) fn clause_owner(
        &mut self,
        clause: &ModelClause,
        location: &Location,
    ) -> Result<(Owner, MemberTerm), SemanticCheckRefusal> {
        let (owner, model) = self.model_owner(&clause.declaration, location)?;
        let owner = if model.alias() == Some("") {
            let source_name = clause
                .declaration
                .node
                .strip_prefix(&format!("ix://{}/", clause.declaration.package))
                .and_then(|path| path.split('/').next())
                .ok_or_else(|| {
                    fault(
                        location,
                        KeyFault::UnknownDeclaration(clause.declaration.clone()),
                    )
                })?;
            Owner::Source(
                self.source_owners
                    .get(source_name)
                    .cloned()
                    .unwrap_or_else(|| self.owner.clone()),
            )
        } else {
            Owner::Model(owner)
        };
        let spelling = self.text_literal(clause_spelling(clause.kind), location)?;
        Ok((owner, MemberTerm::bound("clause", spelling)))
    }
}

/// The source site that selected a model is the owning unit's real reference
/// for generated value-type nodes retained from that model.
fn selected_model_type_location(model: &AdmittedModel, fallback: &Location) -> Location {
    model
        .alias()
        .filter(|alias| !alias.is_empty())
        .map(type_declaration)
        .unwrap_or_else(|| fallback.clone())
}

/// The `Origin` name of the `index`th dimension-equivalence declaration, the
/// key its anchor occurrence's region resolves under.
pub(crate) fn equivalence_origin(index: usize) -> String {
    format!("dimension equivalence {index}")
}

fn mismatch(location: &Location) -> SemanticCheckRefusal {
    refuse(
        location,
        CheckCause::IllTyped(filament_exact::IllTypedCause::TypeMismatch),
    )
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests;

/// How a selected model union case carries its payload, before any node is
/// lowered.
#[derive(Debug, Eq, PartialEq)]
pub(super) enum UnionPayloadForm<'p> {
    /// A nullary case.
    None,
    /// The alias-resolved payload type is `Clock` itself.
    Clock,
    /// One checked data position.
    Data(&'p ValueType),
}

/// The payload form of a union case from its authored payload type and its
/// checked data positions, or `None` when the case has no model-union payload
/// form. A payload is a Clock place only when its alias-resolved type is
/// `Clock`; a collection over `Clock`, or a payload with several data
/// positions, has no form, and is never read as a Clock because it has no
/// data position.
pub(super) fn union_payload_form<'p>(
    payload: Option<&ValueTypeRef>,
    positions: &'p [ValueType],
    records: &BTreeMap<DeclarationKey, DomainPackageRecord>,
) -> Option<UnionPayloadForm<'p>> {
    match (payload, positions) {
        (None, []) => Some(UnionPayloadForm::None),
        (Some(payload), []) => {
            match crate::model::domain_package::unaliased(payload, |key| records.get(key)) {
                Some((ValueTypeRef::Clock, 0)) => Some(UnionPayloadForm::Clock),
                _ => None,
            }
        }
        (Some(_), [original]) => Some(UnionPayloadForm::Data(original)),
        _ => None,
    }
}

/// FR-569 "Source-object identity rows": the owners of a source object's
/// effective view, inherited types first in `extends` order and the type
/// itself last. A field's place in the view is its owner's index here, then
/// its declared position; the node body and the identity row both order their
/// bindings by it.
#[implements("FR-569-AC-6", "FR-569-AC-8")]
pub fn source_object_owner_chain<'a>(
    supertypes_of: impl Fn(&DeclarationKey) -> Option<&'a [DeclarationKey]>,
    object: &'a DeclarationKey,
) -> Vec<&'a DeclarationKey> {
    let mut chain: Vec<&DeclarationKey> = Vec::new();
    let mut stack = vec![(object, 0_usize)];
    while let Some((key, next)) = stack.pop() {
        let supertypes = supertypes_of(key).unwrap_or(&[]);
        match supertypes.get(next) {
            Some(parent) => {
                stack.push((key, next + 1));
                if !chain.contains(&parent) && !stack.iter().any(|(held, _)| *held == parent) {
                    stack.push((parent, 0));
                }
            }
            None => {
                if !chain.contains(&key) {
                    chain.push(key);
                }
            }
        }
    }
    chain
}

/// A position of the place walk: a member, or the type a member holds.
enum PlaceNode<'m> {
    /// A member `field`, whose place so far is `at`.
    Field {
        field: &'m crate::model::domain_package::FieldMemberRecord,
        at: PackagePlace,
    },
    /// A value of type `value_ref` below the place `at`.
    Below {
        value_ref: &'m crate::model::domain_package::ValueTypeRef,
        at: PackagePlace,
        reached: String,
        above: bool,
        own: bool,
    },
}

/// The state of one place walk: the model, the record types on the path and
/// the places found. A node's frame says whether it pushed its type on
/// `visiting`, to pop it when its children are done.
struct PlaceWalk<'s, 'm> {
    model: &'m AdmittedModel,
    visiting: &'s mut Vec<&'m DeclarationKey>,
    places: &'s mut Vec<PackagePlace>,
    exact: Exact<'s>,
}

impl<'m> Fold for PlaceWalk<'_, 'm> {
    type Node = PlaceNode<'m>;
    type Frame = bool;
    type Out = ();
    type Err = Stop;

    fn enter(
        &mut self,
        node: PlaceNode<'m>,
        kids: &mut Kids<'_, '_, PlaceNode<'m>>,
    ) -> Result<Entered<bool, ()>, Self::Err> {
        match node {
            PlaceNode::Field { field, at } => self.model.enter_field(field, at, kids, self.exact),
            PlaceNode::Below {
                value_ref,
                at,
                reached,
                above,
                own,
            } => self.model.enter_below(
                value_ref,
                at,
                reached,
                above,
                own,
                self.visiting,
                self.places,
                kids,
                self.exact,
            ),
        }
    }

    fn exit(&mut self, pushed: bool, _kids: &mut [()]) -> Result<(), Self::Err> {
        if pushed {
            self.visiting.pop();
        }
        Ok(())
    }
}

/// The fold of [`AdmittedModel::type_bears_clock`]: a type bears a clock
/// when one of the types it holds does, or it holds `Clock`.
struct ClockWalk<'s, 'm> {
    model: &'m AdmittedModel,
    visiting: &'s mut Vec<&'m DeclarationKey>,
}

impl<'m> Fold for ClockWalk<'_, 'm> {
    type Node = &'m DeclarationKey;
    /// Whether the type holds a clock already (without its child types).
    type Frame = bool;
    type Out = bool;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        key: &'m DeclarationKey,
        kids: &mut Kids<'_, '_, &'m DeclarationKey>,
    ) -> Result<Entered<bool, bool>, Self::Err> {
        use crate::model::domain_package::ValueTypeRef;
        let model = self.model;
        Ok(match model.declarations.records.get(key) {
            Some(
                DomainPackageRecord::RecordValueType(_)
                | DomainPackageRecord::TupleValueType(_)
                | DomainPackageRecord::Enum(_),
            ) if !self.visiting.contains(&key) => {
                self.visiting.push(key);
                // The members in record order, up to the first that holds a
                // clock; each member type the walk must still ask is a child.
                let mut bears = false;
                for record in model.declarations.records.values() {
                    let (owner, value_type) = match record {
                        DomainPackageRecord::FieldMember(field) => {
                            (&field.owner, &field.value_type)
                        }
                        DomainPackageRecord::TuplePosition(position) => {
                            (&position.owner, &position.value_type)
                        }
                        DomainPackageRecord::Variant(case) => {
                            let Some(payload) = &case.payload_type else {
                                continue;
                            };
                            (&case.owner, payload)
                        }
                        _ => continue,
                    };
                    if owner != key {
                        continue;
                    }
                    match value_type {
                        ValueTypeRef::Clock => {
                            bears = true;
                            break;
                        }
                        ValueTypeRef::Package(inner) => kids.push(inner),
                        ValueTypeRef::Native(_) | ValueTypeRef::Unit(_) => {}
                        ValueTypeRef::Resolved(value_type) => {
                            if model.resolved_bears_clock(value_type) {
                                bears = true;
                                break;
                            }
                        }
                    }
                }
                Entered::Open(bears)
            }
            Some(
                record @ (DomainPackageRecord::SequenceType(_)
                | DomainPackageRecord::OptionType(_)
                | DomainPackageRecord::MapType(_)
                | DomainPackageRecord::AliasType(_)),
            ) if !self.visiting.contains(&key) => {
                let named = match record {
                    DomainPackageRecord::SequenceType(sequence) => &sequence.items,
                    DomainPackageRecord::OptionType(option) => &option.inner,
                    DomainPackageRecord::MapType(map) => &map.values,
                    DomainPackageRecord::AliasType(alias) => &alias.target,
                    _ => return Ok(Entered::Done(false)),
                };
                self.visiting.push(key);
                let mut bears = false;
                match crate::model::domain_package::unaliased(named, |key| {
                    model.declarations.records.get(key)
                }) {
                    Some((ValueTypeRef::Clock, _)) => bears = true,
                    Some((ValueTypeRef::Package(inner), _)) => kids.push(inner),
                    _ => {}
                }
                Entered::Open(bears)
            }
            _ => Entered::Done(false),
        })
    }

    fn after_child(&mut self, bears: &mut bool, child: &bool) -> Result<Flow, Self::Err> {
        if *child {
            *bears = true;
            return Ok(Flow::Skip);
        }
        Ok(Flow::Continue)
    }

    fn exit(&mut self, bears: bool, _kids: &mut [bool]) -> Result<bool, Self::Err> {
        self.visiting.pop();
        Ok(bears)
    }
}

/// FR-356-AC-9: the clock-place walks of the admitted model keep the native
/// stack constant however deeply the package's types nest, and agree with the
/// recursive walks they replaced on every shallow type.
#[cfg(test)]
mod stack_safe {
    use super::*;
    use crate::model::accounting::ModelNormalizationLimits;
    use crate::model::domain_package::{
        AliasTypeRecord, EnumRecord, FieldMemberRecord, MapTypeRecord, Multiplicity,
        NativeValueType, ObjectTypeRecord, OptionTypeRecord, RecordValueTypeRecord,
        SequenceTypeRecord, TuplePositionRecord, TupleValueTypeRecord, VariantRecord,
    };
    use crate::model::normalize::{normalize, NormalizeOutcome};
    use crate::small_stack::on_small_stack;
    use filament_exact::Presence;
    use ix_trace_rs::trace;

    /// The recursive walks the folds replaced, kept as the oracle.
    impl AdmittedModel {
        fn rendered_recursive(
            &self,
            value_type: &crate::model::domain_package::ValueTypeRef,
        ) -> Option<String> {
            use crate::model::domain_package::ValueTypeRef;
            let mut wrappers = 0_usize;
            let mut named = value_type;
            let mut steps = 0_usize;
            let base = loop {
                steps += 1;
                match named {
                    ValueTypeRef::Clock => break Some("ix://filament/native/Clock".to_owned()),
                    ValueTypeRef::Native(native) => {
                        break Some(format!("ix://filament/native/{}", native.as_str()));
                    }
                    ValueTypeRef::Unit(name) => break Some(name.clone()),
                    ValueTypeRef::Resolved(value_type) => {
                        break self
                            .resolved_identity(value_type, crate::check::test_exact::exact())
                            .expect("within the fixture limits");
                    }
                    ValueTypeRef::Package(key) => match self.declarations.records.get(key) {
                        Some(DomainPackageRecord::AliasType(alias))
                            if steps <= self.declarations.records.len() =>
                        {
                            named = &alias.target;
                        }
                        Some(DomainPackageRecord::SequenceType(sequence))
                            if steps <= self.declarations.records.len()
                                && sequence.items != *named =>
                        {
                            wrappers += 1;
                            named = &sequence.items;
                        }
                        Some(DomainPackageRecord::MapType(map)) => {
                            let values = self.rendered_recursive(&map.values)?;
                            return rendered_map_type(
                                &self.declarations.records,
                                &map.keys,
                                &values,
                            );
                        }
                        _ => break Some(key.node.clone()),
                    },
                }
            };
            Some((0..wrappers).fold(base?, |inner, _| format!("Sequence<{inner}>")))
        }
        /// The places a member `field` holds below `at`, which already names the
        /// member itself. `visiting` holds the record types on the path, so a
        /// recursive record holds no place twice.
        fn places_of_recursive<'m>(
            &'m self,
            field: &'m crate::model::domain_package::FieldMemberRecord,
            mut at: PackagePlace,
            visiting: &mut Vec<&'m DeclarationKey>,
            places: &mut Vec<PackagePlace>,
        ) {
            // The field step's row: the member's declared type, its collection
            // or `Option` around the type it holds.
            let Some(declared) = self.rendered_recursive(&field.value_type) else {
                return;
            };
            let resolved = matches!(
                &field.value_type,
                crate::model::domain_package::ValueTypeRef::Resolved(_)
            );
            let element_identity = declared.clone();
            let member_type = field_member_type(field, declared);
            at.members
                .push((member_type.clone(), Some(field.key.node.clone())));
            let mut reached = member_type;
            if !single(field) {
                at.path.push(ClockPlaceStep::Slot(
                    filament_checked::construct::clock_collection_shape(
                        field.multiplicity.ordered,
                        field.multiplicity.unique,
                        field.multiplicity.lower,
                        field.multiplicity.upper,
                        false,
                    ),
                ));
                reached = if resolved {
                    element_identity
                } else {
                    element_type(&reached).to_owned()
                };
                if resolved {
                    at.resolved_slots
                        .insert(at.path.len().saturating_sub(1), reached.clone());
                }
                at.members.push((reached.clone(), None));
            }
            let above = at.optional;
            let own = matches!(field.presence, filament_exact::Presence::Optional);
            at.optional |= own;
            self.places_below_recursive(
                &field.value_type,
                at,
                reached,
                above,
                own,
                visiting,
                places,
            );
        }

        /// The places a value of type `value_ref` holds below `at`, which already
        /// names the member holding it. `reached` is the rendered type `at` ends
        /// at, `above` whether an optional member is above the member and `own`
        /// whether the member itself is optional.
        #[allow(clippy::too_many_arguments)]
        fn places_below_recursive<'m>(
            &'m self,
            value_ref: &'m crate::model::domain_package::ValueTypeRef,
            mut at: PackagePlace,
            mut reached: String,
            above: bool,
            own: bool,
            visiting: &mut Vec<&'m DeclarationKey>,
            places: &mut Vec<PackagePlace>,
        ) {
            use crate::model::domain_package::ValueTypeRef;
            // A package sequence type is a slot of an unbounded sequence of its
            // items (FSpec FR-154), a chain of them one slot each, and a package
            // alias the type it aliases.
            let Some((value_type, sequences)) =
                crate::model::domain_package::unaliased(value_ref, |key| {
                    self.declarations.records.get(key)
                })
            else {
                return;
            };
            // Every alias on the way to the clock.
            let mut named = value_ref;
            let mut steps = 0_usize;
            while let ValueTypeRef::Package(key) = named {
                steps += 1;
                if steps > self.declarations.records.len() {
                    break;
                }
                named = match self.declarations.records.get(key) {
                    Some(DomainPackageRecord::AliasType(alias)) => {
                        at.aliases.push(key.clone());
                        &alias.target
                    }
                    Some(DomainPackageRecord::SequenceType(sequence))
                        if sequence.items != *named =>
                    {
                        &sequence.items
                    }
                    _ => break,
                };
            }
            for _ in 0..sequences {
                at.path.push(ClockPlaceStep::Slot(
                    filament_checked::construct::clock_collection_shape(
                        true, false, 0, None, false,
                    ),
                ));
                reached = element_type(&reached).to_owned();
                at.members.push((reached.clone(), None));
            }
            let key = match value_type {
                ValueTypeRef::Clock => {
                    at.bit = own && !above;
                    places.push(at);
                    return;
                }
                ValueTypeRef::Package(key) => key,
                ValueTypeRef::Resolved(value_type) => {
                    self.resolved_places(value_type, at, places, crate::check::test_exact::exact())
                        .expect("within the fixture limits");
                    return;
                }
                ValueTypeRef::Native(_) | ValueTypeRef::Unit(_) => return,
            };
            match self.declarations.records.get(key) {
                Some(DomainPackageRecord::TupleValueType(_)) if !visiting.contains(&key) => {
                    visiting.push(key);
                    let mut positions: Vec<_> = self
                        .declarations
                        .records
                        .values()
                        .filter_map(|record| match record {
                            DomainPackageRecord::TuplePosition(position)
                                if &position.owner == key =>
                            {
                                Some(position)
                            }
                            _ => None,
                        })
                        .collect();
                    positions.sort_by_key(|position| position.ordinal);
                    for position in positions {
                        let mut below = at.clone();
                        below
                            .path
                            .push(ClockPlaceStep::Field(position.ordinal.to_string()));
                        let Some(declared) = self.rendered_recursive(&position.value_type) else {
                            continue;
                        };
                        below
                            .members
                            .push((declared.clone(), Some(position.key.node.clone())));
                        self.places_below_recursive(
                            &position.value_type,
                            below,
                            declared,
                            above || own,
                            false,
                            visiting,
                            places,
                        );
                    }
                    visiting.pop();
                }
                // A variant type: each case whose payload is `Clock` is a place
                // guarded by the case.
                Some(DomainPackageRecord::Enum(variant_type)) => {
                    for record in self.declarations.records.values() {
                        let DomainPackageRecord::Variant(case) = record else {
                            continue;
                        };
                        let clock = case.owner == variant_type.key
                            && case.payload_type.as_ref().is_some_and(|payload| {
                                crate::model::domain_package::unaliased(payload, |key| {
                                    self.declarations.records.get(key)
                                }) == Some((&ValueTypeRef::Clock, 0))
                            });
                        if clock {
                            let mut below = at.clone();
                            below.path.push(ClockPlaceStep::Union(case.case.clone()));
                            below.members.push((
                                "ix://filament/native/Clock".to_owned(),
                                Some(case.key.node.clone()),
                            ));
                            below.case = !below.optional;
                            below.optional = true;
                            places.push(below);
                        }
                    }
                }
                Some(DomainPackageRecord::RecordValueType(_)) if !visiting.contains(&key) => {
                    visiting.push(key);
                    for record in self.declarations.records.values() {
                        let DomainPackageRecord::FieldMember(inner) = record else {
                            continue;
                        };
                        if &inner.owner != key {
                            continue;
                        }
                        let Some(name) =
                            crate::model::intake::member_identity_name(&key.node, &inner.key.node)
                        else {
                            continue;
                        };
                        let mut below = at.clone();
                        below.path.push(ClockPlaceStep::Field(name.to_owned()));
                        self.places_of_recursive(inner, below, visiting, places);
                    }
                    visiting.pop();
                }
                // A package map type: each entry the map holds is a slot selected
                // by its key (FR-230 "Clock collections"), the clocks of its value
                // type below it. The key is never a position and a key place has
                // no place id.
                Some(DomainPackageRecord::MapType(map)) if !visiting.contains(&key) => {
                    visiting.push(key);
                    at.path.push(ClockPlaceStep::Slot(
                        filament_checked::construct::clock_collection_shape(
                            false, true, map.lower, map.upper, true,
                        ),
                    ));
                    let Some(values) = self.rendered_recursive(&map.values) else {
                        visiting.pop();
                        return;
                    };
                    at.members.push((values.clone(), None));
                    self.places_below_recursive(
                        &map.values,
                        at,
                        values,
                        above,
                        false,
                        visiting,
                        places,
                    );
                    visiting.pop();
                }
                _ => {}
            }
        }
        fn type_bears_clock_recursive<'m>(
            &'m self,
            key: &'m DeclarationKey,
            visiting: &mut Vec<&'m DeclarationKey>,
        ) -> bool {
            use crate::model::domain_package::ValueTypeRef;
            match self.declarations.records.get(key) {
                Some(
                    DomainPackageRecord::RecordValueType(_)
                    | DomainPackageRecord::TupleValueType(_)
                    | DomainPackageRecord::Enum(_),
                ) if !visiting.contains(&key) => {
                    visiting.push(key);
                    let bears = self.declarations.records.values().any(|record| {
                        let (owner, value_type) = match record {
                            DomainPackageRecord::FieldMember(field) => {
                                (&field.owner, &field.value_type)
                            }
                            DomainPackageRecord::TuplePosition(position) => {
                                (&position.owner, &position.value_type)
                            }
                            DomainPackageRecord::Variant(case) => {
                                let Some(payload) = &case.payload_type else {
                                    return false;
                                };
                                (&case.owner, payload)
                            }
                            _ => return false,
                        };
                        owner == key
                            && match value_type {
                                ValueTypeRef::Clock => true,
                                ValueTypeRef::Package(inner) => {
                                    self.type_bears_clock_recursive(inner, visiting)
                                }
                                ValueTypeRef::Native(_) | ValueTypeRef::Unit(_) => false,
                                ValueTypeRef::Resolved(value_type) => {
                                    self.resolved_bears_clock(value_type)
                                }
                            }
                    });
                    visiting.pop();
                    bears
                }
                Some(
                    record @ (DomainPackageRecord::SequenceType(_)
                    | DomainPackageRecord::OptionType(_)
                    | DomainPackageRecord::MapType(_)
                    | DomainPackageRecord::AliasType(_)),
                ) if !visiting.contains(&key) => {
                    visiting.push(key);
                    let named = match record {
                        DomainPackageRecord::SequenceType(sequence) => &sequence.items,
                        DomainPackageRecord::OptionType(option) => &option.inner,
                        DomainPackageRecord::MapType(map) => &map.values,
                        DomainPackageRecord::AliasType(alias) => &alias.target,
                        _ => return false,
                    };
                    let bears = match crate::model::domain_package::unaliased(named, |key| {
                        self.declarations.records.get(key)
                    }) {
                        Some((ValueTypeRef::Clock, _)) => true,
                        Some((ValueTypeRef::Package(inner), _)) => {
                            self.type_bears_clock_recursive(inner, visiting)
                        }
                        _ => false,
                    };
                    visiting.pop();
                    bears
                }
                _ => false,
            }
        }

        fn find_places_recursive(&self) -> Vec<PackagePlace> {
            let mut places = Vec::new();
            for record in self.declarations.records.values() {
                let DomainPackageRecord::FieldMember(field) = record else {
                    continue;
                };
                let Some(owner) = self.object_type_id(&field.owner) else {
                    continue;
                };
                let Some(name) =
                    crate::model::intake::member_identity_name(&field.owner.node, &field.key.node)
                else {
                    continue;
                };
                let root = PackagePlace {
                    owner,
                    field: field.key.clone(),
                    path: vec![ClockPlaceStep::Field(name.to_owned())],
                    optional: false,
                    bit: false,
                    case: false,
                    aliases: Vec::new(),
                    declaring: field.owner.node.clone(),
                    members: Vec::new(),
                    resolved_slots: BTreeMap::new(),
                    source: self.source_package.is_some(),
                };
                self.places_of_recursive(field, root, &mut Vec::new(), &mut places);
            }
            places
        }
    }

    fn key(name: &str) -> DeclarationKey {
        DeclarationKey {
            package: "acme/orders".to_owned(),
            node: format!("ix://acme/orders/{name}"),
        }
    }

    fn package(records: Vec<DomainPackageRecord>) -> DomainPackage {
        DomainPackage::new(
            DomainPackageRef {
                identity: "acme/orders".to_owned(),
            },
            records,
        )
    }

    fn call() -> DomainPackageRecord {
        DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: key("Call"),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        })
    }

    fn record_type(name: &str) -> DomainPackageRecord {
        DomainPackageRecord::RecordValueType(RecordValueTypeRecord {
            key: key(name),
            identity_fields: Vec::new(),
            supertypes: Vec::new(),
        })
    }

    fn field(
        owner: &str,
        name: &str,
        value_type: ValueTypeRef,
        presence: Presence,
        many: bool,
    ) -> DomainPackageRecord {
        DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: key(&format!("{owner}/{name}")),
            owner: key(owner),
            value_type,
            multiplicity: if many {
                Multiplicity {
                    lower: 0,
                    upper: Some(3),
                    ordered: true,
                    unique: false,
                }
            } else {
                Multiplicity {
                    lower: 1,
                    upper: Some(1),
                    ordered: false,
                    unique: true,
                }
            },
            presence,
            subsets: Vec::new(),
            redefines: None,
            position: 0,
        })
    }

    fn package_ref(name: &str) -> ValueTypeRef {
        ValueTypeRef::Package(key(name))
    }

    fn map_type(name: &str, keys: ValueTypeRef, values: ValueTypeRef) -> DomainPackageRecord {
        DomainPackageRecord::MapType(MapTypeRecord {
            key: key(name),
            keys,
            values,
            lower: 0,
            upper: Some(2),
        })
    }

    /// The model of `records` as the package's own view admits it.
    fn model_of(package: &DomainPackage) -> crate::model::normalize::EffectiveView {
        match normalize(
            package,
            ModelNormalizationLimits::UNLIMITED,
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        ) {
            NormalizeOutcome::Completed(view) => view,
            other => panic!("the package normalizes: {other:?}"),
        }
    }

    /// Records covering every arm of the walks: records (one recursive),
    /// a tuple, a variant type, aliases, sequences, an option, and maps (one
    /// of maps), below optional and collection fields of one object type.
    fn shallow_package() -> DomainPackage {
        let required = Presence::Required;
        let optional = Presence::Optional;
        let mut records = vec![
            call(),
            record_type("Rec"),
            field("Rec", "x", ValueTypeRef::Clock, required, false),
            field("Rec", "next", package_ref("Rec"), optional, false),
            field("Rec", "m", package_ref("M"), required, false),
            field(
                "Rec",
                "n",
                ValueTypeRef::Native(NativeValueType::Integer),
                required,
                false,
            ),
            record_type("Plain"),
            field(
                "Plain",
                "n",
                ValueTypeRef::Native(NativeValueType::Integer),
                required,
                false,
            ),
            DomainPackageRecord::TupleValueType(TupleValueTypeRecord { key: key("T") }),
            DomainPackageRecord::TuplePosition(TuplePositionRecord {
                key: key("T/p1"),
                owner: key("T"),
                ordinal: 1,
                value_type: package_ref("Rec"),
            }),
            DomainPackageRecord::TuplePosition(TuplePositionRecord {
                key: key("T/p0"),
                owner: key("T"),
                ordinal: 0,
                value_type: ValueTypeRef::Clock,
            }),
            DomainPackageRecord::Enum(EnumRecord {
                key: key("E"),
                name: "E".to_owned(),
                members: vec!["a".to_owned(), "b".to_owned()],
            }),
            DomainPackageRecord::Variant(VariantRecord {
                key: key("E/a"),
                owner: key("E"),
                case: "a".to_owned(),
                payload_type: Some(ValueTypeRef::Clock),
                position: 0,
            }),
            DomainPackageRecord::Variant(VariantRecord {
                key: key("E/b"),
                owner: key("E"),
                case: "b".to_owned(),
                payload_type: None,
                position: 1,
            }),
            DomainPackageRecord::AliasType(AliasTypeRecord {
                key: key("A"),
                target: ValueTypeRef::Clock,
            }),
            DomainPackageRecord::AliasType(AliasTypeRecord {
                key: key("B"),
                target: package_ref("Rec"),
            }),
            DomainPackageRecord::SequenceType(SequenceTypeRecord {
                key: key("S"),
                items: ValueTypeRef::Clock,
            }),
            DomainPackageRecord::SequenceType(SequenceTypeRecord {
                key: key("SS"),
                items: package_ref("S"),
            }),
            DomainPackageRecord::SequenceType(SequenceTypeRecord {
                key: key("SR"),
                items: package_ref("Rec"),
            }),
            DomainPackageRecord::OptionType(OptionTypeRecord {
                key: key("O"),
                inner: package_ref("Rec"),
            }),
            map_type(
                "M",
                ValueTypeRef::Native(NativeValueType::Text),
                ValueTypeRef::Clock,
            ),
            map_type(
                "MR",
                ValueTypeRef::Native(NativeValueType::Integer),
                package_ref("Rec"),
            ),
            map_type(
                "MM",
                ValueTypeRef::Native(NativeValueType::Text),
                package_ref("M"),
            ),
            map_type(
                "MS",
                ValueTypeRef::Native(NativeValueType::Text),
                package_ref("SS"),
            ),
            map_type("MU", ValueTypeRef::Clock, ValueTypeRef::Clock),
            map_type(
                "MP",
                ValueTypeRef::Native(NativeValueType::Text),
                package_ref("Plain"),
            ),
        ];
        let held = [
            "Rec", "Plain", "T", "E", "A", "B", "S", "SS", "SR", "O", "M", "MR", "MM", "MS", "MU",
            "MP",
        ];
        for (index, name) in held.iter().enumerate() {
            let own = if index % 2 == 0 { required } else { optional };
            records.push(field("Call", name, package_ref(name), own, index % 3 == 0));
            records.push(field(
                "Call",
                &format!("{name}Many"),
                package_ref(name),
                required,
                true,
            ));
        }
        records.push(field("Call", "clock", ValueTypeRef::Clock, optional, false));
        package(records)
    }

    fn admitted(package: &DomainPackage) -> AdmittedModel {
        let view = model_of(package);
        AdmittedModel::new(
            package,
            &view,
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        )
        .expect("the view is the package's own")
    }

    /// Every type reference the walks are asked about.
    fn references(package: &DomainPackage) -> Vec<ValueTypeRef> {
        let mut references = vec![
            ValueTypeRef::Clock,
            ValueTypeRef::Native(NativeValueType::Text),
            ValueTypeRef::Unit("u".to_owned()),
        ];
        references.extend(
            package
                .records
                .iter()
                .map(|record| ValueTypeRef::Package(record.key().clone())),
        );
        references
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_places_below_matches_recursive() {
        let package = shallow_package();
        let model = admitted(&package);
        let oracle = model.find_places_recursive();
        assert!(oracle.len() > 30, "{}", oracle.len());
        assert_eq!(model.clock_places(), &oracle[..]);
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_rendered_matches_recursive() {
        let package = shallow_package();
        let model = admitted(&package);
        let mut rendered = 0;
        for reference in references(&package) {
            let new = model
                .rendered(&reference, crate::check::test_exact::exact())
                .expect("within the fixture limits");
            assert_eq!(new, model.rendered_recursive(&reference), "{reference:?}");
            rendered += usize::from(new.is_some());
        }
        assert!(rendered > 10);
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_type_bears_clock_matches_recursive() {
        let package = shallow_package();
        let model = admitted(&package);
        let (mut bears, mut not) = (0, 0);
        for record in &package.records {
            let key = record.key();
            let new = model.type_bears_clock(key, &mut Vec::new());
            assert_eq!(
                new,
                model.type_bears_clock_recursive(key, &mut Vec::new()),
                "{key:?}"
            );
            if new {
                bears += 1;
            } else {
                not += 1;
            }
        }
        assert!(bears > 5 && not > 5, "{bears} {not}");
    }

    /// `R0` holds a clock; `Ri` holds `R(i-1)`; the object type holds `Rn`.
    fn chain_package(depth: usize) -> DomainPackage {
        let mut records = vec![call(), record_type("R0")];
        records.push(field(
            "R0",
            "f",
            ValueTypeRef::Clock,
            Presence::Required,
            false,
        ));
        for level in 1..=depth {
            records.push(record_type(&format!("R{level}")));
            records.push(field(
                &format!("R{level}"),
                "f",
                package_ref(&format!("R{}", level - 1)),
                Presence::Required,
                false,
            ));
        }
        records.push(field(
            "Call",
            "top",
            package_ref(&format!("R{depth}")),
            Presence::Required,
            false,
        ));
        package(records)
    }

    /// A clock `10,000` records below a field is one place, found without a
    /// native frame per record. The depth is set by cost, not by the stack:
    /// each record on the path clones the place built so far (its `path` and
    /// `members` grow by one step per record), so the walk is cubic-ish in
    /// the depth over all the records; 10,000 is the depth that runs in about
    /// ten seconds. The recursive walk it replaced cloned the same way.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_places_below_deep() {
        const DEPTH: usize = 10_000;
        let package = chain_package(DEPTH);
        let view = model_of(&package);
        on_small_stack(move || {
            let model = AdmittedModel::new(
                &package,
                &view,
                crate::check::test_exact::bounds(),
                crate::check::test_exact::storage(),
            )
            .expect("the view is the package's own");
            let places = model.clock_places();
            assert_eq!(places.len(), 1);
            assert_eq!(places[0].path.len(), DEPTH + 2);
        });
    }

    /// The record type `10,000` records above a clock bears it. The depth is
    /// set by cost: each level scans every record and `visiting` (quadratic
    /// in the depth), and building the model walks the same chain for its
    /// places (the clone cost above); the recursive walk had the same cost.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_type_bears_clock_deep() {
        const DEPTH: usize = 10_000;
        let package = chain_package(DEPTH);
        let view = model_of(&package);
        on_small_stack(move || {
            let model = AdmittedModel::new(
                &package,
                &view,
                crate::check::test_exact::bounds(),
                crate::check::test_exact::storage(),
            )
            .expect("the view is the package's own");
            let top = key(&format!("R{DEPTH}"));
            assert!(model.type_bears_clock(&top, &mut Vec::new()));
            assert!(!model.type_bears_clock(&key("Call"), &mut Vec::new()));
        });
    }

    /// A package map type `100,000` maps deep renders as the nested text,
    /// written once.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_rendered_deep() {
        const DEPTH: usize = 100_000;
        let mut records = vec![call()];
        records.push(map_type(
            "M0",
            ValueTypeRef::Native(NativeValueType::Text),
            ValueTypeRef::Clock,
        ));
        for level in 1..=DEPTH {
            records.push(map_type(
                &format!("M{level}"),
                ValueTypeRef::Native(NativeValueType::Text),
                package_ref(&format!("M{}", level - 1)),
            ));
        }
        let package = package(records);
        let view = model_of(&package);
        on_small_stack(move || {
            let model = AdmittedModel::new(
                &package,
                &view,
                crate::check::test_exact::bounds(),
                crate::check::test_exact::storage(),
            )
            .expect("the view is the package's own");
            let text = model
                .rendered(
                    &package_ref(&format!("M{DEPTH}")),
                    crate::check::test_exact::exact(),
                )
                .expect("within the fixture limits")
                .expect("the maps render");
            let expected = format!(
                "{}ix://filament/native/Clock{}",
                "Map<Text, ".repeat(DEPTH + 1),
                ">".repeat(DEPTH + 1)
            );
            assert_eq!(text, expected);
        });
    }
}
