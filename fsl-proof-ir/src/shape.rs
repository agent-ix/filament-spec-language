// SPDX-License-Identifier: AGPL-3.0-or-later
//! Semantic shapes, separate from any tool's physical representation.

use filament_exact::{
    BoundedQuantityType, Bounds, CardinalityBound, CarriedQuantityType, CollectionKind,
    CollectionType, DecimalType, EffectiveId, EnumShape, FieldValue, FloatType, IntegerInterval,
    MapType, NodeKey, ObjectReference, PopulationId, RationalDomain, Stop, StorageBudget, TextType,
    UnionMember, UnitId, UniverseId, ValueType,
};
use ix_trace_rs::implements;

use crate::inventory::ShapeFamily;
use crate::term::{Declaration, FieldId, ShapeId};

mod project;
pub use fsl_package_base::unit_world::AdmittedUnitWorld;
pub(crate) use project::copy_member;
pub use project::{
    Declarations, DeclaredArm, DeclaredField, DomainSite, DomainStep, Nominal, QueryBinders,
};

/// The mathematical integer carrier before physical realization.
#[derive(Clone, Copy, Debug)]
pub enum Extent<'a> {
    /// Both endpoints of this declared interval are inclusive.
    Finite(&'a IntegerInterval),
    /// Unbounded mathematical integers.
    Mathematical,
}

/// Cardinality or recursive size, independent of its storage representation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Size {
    /// The original inclusive lower and upper bounds.
    Finite(CardinalityBound),
    /// No finite size was imposed by the declared type.
    Mathematical,
}

/// Ordering and duplicate semantics of a repeated shape.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Order {
    /// Ordered occurrences.
    Sequence,
    /// Unique keys in canonical order.
    Set,
    /// Canonical key order and retained multiplicities.
    Bag,
    /// Unique keys in first-occurrence order.
    OrderedSet,
}

impl From<CollectionKind> for Order {
    fn from(value: CollectionKind) -> Self {
        match value {
            CollectionKind::Sequence => Self::Sequence,
            CollectionKind::Set => Self::Set,
            CollectionKind::Bag => Self::Bag,
            CollectionKind::OrderedSet => Self::OrderedSet,
        }
    }
}

/// The exact distinction among absence, null and a value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Presence {
    /// Only an admitted value.
    Required,
    /// Absent or an admitted value.
    Optional,
    /// Null or an admitted value.
    Nullable,
    /// Absent, null or an admitted value.
    OptionalNullable,
}

/// The declared law of a scalar before choosing any physical width or layout.
#[derive(Clone, Copy, Debug)]
pub enum ScalarLaw<'a> {
    /// Exact integral arithmetic on the selected extent.
    Integral(Extent<'a>),
    /// Exact reduced fractions in the declared numerator and denominator domains.
    Fraction(&'a RationalDomain),
    /// The exact decimal coefficient, scale, rounding and loss domain.
    Decimal(&'a DecimalType),
    /// The original IEEE width and rounding mode.
    Ieee(FloatType),
    /// A quantity preserving the original unit and carrier.
    Quantity(QuantityDomain<'a>),
    /// One Unicode scalar with the original sequence profile.
    Unicode(UnicodeProfile),
    /// An octet.
    Octet,
    /// Opaque UUID identity.
    Uuid,
    /// Signed POSIX epoch nanoseconds.
    Timestamp,
    /// Canonical clock place identity and universe.
    ClockReference,
    /// An Exact canonical JSON number.
    JsonAtom,
}

/// The original quantity declaration and its retained constraints.
#[derive(Clone, Copy, Debug)]
pub enum QuantityDomain<'a> {
    /// Unit-only declaration.
    Unit(&'a UnitId),
    /// Original unit and representation carrier.
    Carrier(&'a CarriedQuantityType),
    /// Original unit, carrier and additional bounds.
    Bounded(&'a BoundedQuantityType),
}

/// The admitted profile of a scalar sequence.
#[derive(Clone, Copy, Debug)]
pub enum UnicodeProfile {
    /// The checked normalization profile and retained text bounds.
    Text(TextType),
    /// Raw Unicode scalars.
    Raw,
}

/// The original identity of a field before allocating its program-local ID.
#[derive(Clone, Copy, Debug)]
pub enum FieldInput<'a> {
    /// A named field of the checked record or union declaration.
    Named {
        /// The checked owner of the field.
        declaration: Declaration<'a>,
        /// The original authored name.
        name: &'a str,
        /// Its checked position.
        position: u32,
    },
    /// An unnamed tuple or union-payload position.
    Position {
        /// The checked owner of the position.
        declaration: Declaration<'a>,
        /// The original declared position.
        position: u32,
    },
    /// An original object attribute in its effective slot order.
    ObjectAttribute {
        /// The checked declaration that owns the actual attribute.
        declaration: Declaration<'a>,
        /// The field's original name.
        name: &'a str,
        /// The attribute slot on the effective object type.
        position: u32,
    },
    /// A position in a built-in option or JSON payload.
    BuiltinPayload(u32),
}

/// An exact declared field in a product or sum payload.
#[derive(Clone, Debug)]
pub struct Field {
    pub(crate) name: FieldId,
    pub(crate) shape: ShapeId,
    pub(crate) presence: Presence,
}

impl Field {
    /// The declaration field or tuple position represented by the slot.
    pub const fn name(&self) -> FieldId {
        self.name
    }
    /// The field's original shape in the same graph.
    pub const fn shape(&self) -> ShapeId {
        self.shape
    }
    /// The original presence and nullability semantics.
    pub const fn presence(&self) -> Presence {
        self.presence
    }
}

/// A single active arm of an option, union or JSON sum.
#[derive(Clone, Debug)]
pub struct Arm {
    pub(crate) tag: Tag,
    pub(crate) payload: Box<[Field]>,
    pub(crate) member: Option<UnionMember>,
    pub(crate) record: Option<NodeKey>,
    pub(crate) clock_places: Box<[u64]>,
}

impl Arm {
    /// The active tag in declaration order.
    pub const fn tag(&self) -> Tag {
        self.tag
    }
    /// The ordered payload of this arm.
    pub fn payload(&self) -> &[Field] {
        &self.payload
    }
    /// The original admitted member of a nominal union.
    pub fn member(&self) -> Option<&UnionMember> {
        self.member.as_ref()
    }

    /// The original concrete record declaration in a record family arm.
    pub fn record(&self) -> Option<&NodeKey> {
        self.record.as_ref()
    }

    /// Original declared clock-place positions, separate from data payload slots.
    pub fn clock_places(&self) -> &[u64] {
        &self.clock_places
    }
}

/// A declared discriminant in the ordered sum.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Tag(pub(crate) u32);

impl Tag {
    /// The discriminator's checked position.
    pub const fn position(self) -> u32 {
        self.0
    }
}

/// The retained owner of nominal product fields.
#[derive(Clone, Copy, Debug)]
pub enum ProductDeclaration<'a> {
    /// A record declaration with its original instance.
    Record(Declaration<'a>),
    /// A positional tuple declaration.
    Tuple(Declaration<'a>),
}

/// The retained owner of the alternatives of a sum.
#[derive(Clone, Copy, Debug)]
pub enum SumDeclaration<'a> {
    /// The fixed None and Some alternatives.
    Option,
    /// A checked declaration with its original instance.
    Union(Declaration<'a>),
    /// An ancestor slot with multiple original concrete record declarations.
    RecordFamily(Declaration<'a>),
    /// The recursive Exact JSON object value.
    Json,
}

/// A reference's typed target and original population identity.
#[derive(Clone, Copy, Debug)]
pub struct ReferenceDomain<'a> {
    pub(crate) target: &'a EffectiveId,
    pub(crate) population: &'a PopulationId,
    source: Option<ReferenceMembers<'a>>,
}

#[derive(Clone, Copy)]
struct ReferenceMembers<'a> {
    declared: &'a [(EffectiveId, UniverseId)],
    types: &'a dyn ReferenceTypeCatalog,
}

impl std::fmt::Debug for ReferenceMembers<'_> {
    fn fmt(&self, printer: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        printer.debug_list().entries(self.declared).finish()
    }
}

/// The original model's bounded type conformity relation.
pub trait ReferenceTypeCatalog: Sync {
    /// Whether `actual` conforms to `expected`, including identity.
    fn conforms(
        &self,
        actual: &EffectiveId,
        expected: &EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop>;

    /// Static conformance between declared types, including abstract types.
    fn conforms_declared(
        &self,
        actual: &EffectiveId,
        expected: &EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        self.conforms(actual, expected, bounds, storage)
    }

    /// Visit every concrete type in the original finite declaration catalog.
    ///
    /// False denotes an owner that cannot supply a complete census.
    fn visit_concrete_types<'a>(
        &'a self,
        _: &Bounds,
        _: &StorageBudget,
        _: &mut dyn FnMut(&'a EffectiveId) -> Result<(), Stop>,
    ) -> Result<bool, Stop> {
        Ok(false)
    }
}

/// The live key census borrowed from the admitted original snapshot.
#[derive(Clone, Copy)]
pub struct PopulationObservation<'a> {
    members: &'a [ObjectReference],
    complete: bool,
    values: Option<&'a dyn PopulationValues>,
}

impl std::fmt::Debug for PopulationObservation<'_> {
    fn fmt(&self, printer: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        printer
            .debug_struct("PopulationObservation")
            .field("members", &self.members)
            .field("complete", &self.complete)
            .finish_non_exhaustive()
    }
}

/// Borrow live slots from the original admitted model snapshot.
pub trait PopulationValues: Sync {
    /// Return an object's original attribute at its effective slot position.
    fn field(&self, object: &ObjectReference, position: usize) -> Option<(&str, &FieldValue)>;
}

impl<'a> PopulationObservation<'a> {
    /// Borrow the source's live keys in the snapshot's admitted order.
    pub const fn project(members: &'a [ObjectReference], complete: bool) -> Self {
        Self {
            members,
            complete,
            values: None,
        }
    }

    /// Join this census to its original snapshot's live field owner.
    pub const fn with_values(mut self, values: &'a dyn PopulationValues) -> Self {
        self.values = Some(values);
        self
    }

    /// Live identity slots of this population, in its original order.
    pub const fn members(&self) -> &'a [ObjectReference] {
        self.members
    }

    /// Whether the snapshot supplies a complete census for this population.
    pub const fn complete(&self) -> bool {
        self.complete
    }

    pub(crate) const fn values(&self) -> Option<&'a dyn PopulationValues> {
        self.values
    }

    /// Whether these slots are borrowed from the exact supplied snapshot store.
    pub fn has_field_owner(&self, candidate: &dyn PopulationValues) -> bool {
        self.values
            .is_some_and(|original| std::ptr::addr_eq(original, candidate))
    }
}

/// The checked field layout for one concrete population object type.
#[derive(Clone, Debug)]
pub struct PopulationObject<'a> {
    pub(crate) concrete: &'a EffectiveId,
    pub(crate) fields: Box<[Field]>,
}

/// The traversal direction declared by a model relationship.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RelationshipDirection {
    /// Navigation from the source to the target.
    SourceToTarget,
    /// Navigation from the target to the source.
    TargetToSource,
    /// Navigation in both directions.
    Bidirectional,
    /// A relationship with no directional distinction.
    Undirected,
}

/// The optional declared multiplicity at one relationship end.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RelationshipMultiplicity {
    /// Minimum declared occurrence count.
    pub minimum: u64,
    /// Maximum count, when specified.
    pub maximum: Option<u64>,
    /// Whether this end preserves an authored position.
    pub ordered: bool,
    /// Whether this end excludes duplicate members.
    pub unique: bool,
}

/// The binding and multiplicity of a model relationship's end.
#[derive(Clone, Copy, Debug)]
pub struct RelationshipEnd<'a> {
    /// The original declared object type.
    pub object: &'a EffectiveId,
    /// The original role name, when present.
    pub role: Option<&'a str>,
    /// The declared multiplicity, when present.
    pub multiplicity: Option<RelationshipMultiplicity>,
}

/// The original checked model declaration of a relationship.
#[derive(Clone, Copy, Debug)]
pub struct RelationshipDeclaration<'a> {
    /// The declaring model package's identity.
    pub package: &'a str,
    /// The exact original declaration key within its package.
    pub node: &'a str,
    /// Original source and target ends in that order.
    pub ends: [RelationshipEnd<'a>; 2],
    /// The original declared navigation direction.
    pub direction: RelationshipDirection,
}

/// One link borrowed from an admitted original extent.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RelationshipLink<'a> {
    /// Whole source and target references in original side order.
    pub ends: [&'a ObjectReference; 2],
    /// Original positions at the corresponding ends, preserving gaps.
    pub positions: [Option<u64>; 2],
    /// Original population names when this link came from a document.
    /// The reference supplies each associated object key.
    pub authored_populations: Option<[&'a str; 2]>,
}

/// An alternate admitted snapshot for the original program's population shapes.
/// Its rows remain borrowed for the duration of one transport walk.
pub trait PopulationSnapshot {
    /// Resolve the original population key through the supplied snapshot's
    /// authority. The original census provides the source custody check.
    fn population<'a>(
        &'a self,
        key: &PopulationId,
        original: PopulationObservation<'_>,
    ) -> Option<PopulationObservation<'a>>;

    /// Visit a relationship's listed completeness and original link order
    /// using the declaration selected by the program.
    fn relationship<'a>(
        &'a self,
        declaration: RelationshipDeclaration<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
        visit: &mut dyn FnMut(
            Option<bool>,
            &mut dyn Iterator<Item = RelationshipLink<'a>>,
        ) -> Result<(), Stop>,
    ) -> Result<(), Stop>;
}

/// An original population relationship and its optional listed observation.
#[derive(Clone, Debug)]
pub struct PopulationRelationship<'a> {
    pub(crate) declaration: RelationshipDeclaration<'a>,
    pub(crate) complete: Option<bool>,
    pub(crate) links: Box<[RelationshipLink<'a>]>,
}

impl<'a> PopulationRelationship<'a> {
    /// The original declared endpoints and identity.
    pub const fn declaration(&self) -> RelationshipDeclaration<'a> {
        self.declaration
    }

    /// The listed extent's completeness, or None for an unlisted extent.
    pub const fn complete(&self) -> Option<bool> {
        self.complete
    }

    /// The original listed links in the snapshot's retained order.
    pub fn links(&self) -> &[RelationshipLink<'a>] {
        &self.links
    }
}

impl<'a> PopulationObject<'a> {
    /// The original effective object type.
    pub const fn concrete(&self) -> &'a EffectiveId {
        self.concrete
    }

    /// Every field in that type's effective declaration order.
    pub fn fields(&self) -> &[Field] {
        &self.fields
    }
}

impl<'a> ReferenceDomain<'a> {
    /// Borrow the checked target and population from their original admission.
    pub const fn project(target: &'a EffectiveId, population: &'a PopulationId) -> Self {
        Self {
            target,
            population,
            source: None,
        }
    }

    /// Retain the original model's concrete type and universe witnesses.
    ///
    /// The declaration owner supplies the population's existing provenance
    /// and its original model. This projection does not inspect the current
    /// live object keys.
    #[implements("FSpec-FR-840-AC-5")]
    pub fn project_members(
        target: &'a EffectiveId,
        population: &'a PopulationId,
        declared: &'a [(EffectiveId, UniverseId)],
        types: &'a dyn ReferenceTypeCatalog,
    ) -> Self {
        Self {
            target,
            population,
            source: Some(ReferenceMembers { declared, types }),
        }
    }

    /// The declared target; runtime liveness is a separate observation.
    pub const fn target(&self) -> &'a EffectiveId {
        self.target
    }
    /// The original population that owns the identity.
    pub const fn population(&self) -> &'a PopulationId {
        self.population
    }

    pub(crate) fn admits_upcast(
        &self,
        target: &Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<bool>, Stop> {
        let (Some(source), Some(destination)) = (self.source, target.source) else {
            return Ok(None);
        };
        bounds.poll()?;
        if self.population != target.population || !std::ptr::eq(source.types, destination.types) {
            return Ok(Some(false));
        }
        source
            .types
            .conforms_declared(self.target, target.target, bounds, storage)
            .map(Some)
    }

    pub(crate) fn with_target(self, target: &'a EffectiveId) -> Self {
        Self { target, ..self }
    }

    /// Original declared member types and universes, including abstract bases.
    pub fn declared_types(&self) -> Option<&'a [(EffectiveId, UniverseId)]> {
        self.source.map(|source| source.declared)
    }

    /// Visit the complete finite concrete type and universe rank domain.
    ///
    /// The owner visits the original catalog without consulting live object
    /// keys. A repeated compatible universe is emitted once for each concrete
    /// type. False means the declaration owner lacks a complete census.
    pub fn visit_concrete_members(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
        mut receive: impl FnMut(&'a EffectiveId, &'a UniverseId) -> Result<(), Stop>,
    ) -> Result<bool, Stop> {
        bounds.poll()?;
        let Some(source) = self.source else {
            return Ok(false);
        };
        source
            .types
            .visit_concrete_types(bounds, storage, &mut |actual| {
                bounds.poll()?;
                if !source
                    .types
                    .conforms(actual, self.target, bounds, storage)?
                {
                    return Ok(());
                }
                for (index, (declared, universe)) in source.declared.iter().enumerate() {
                    bounds.poll()?;
                    if !source.types.conforms(actual, declared, bounds, storage)? {
                        continue;
                    }
                    let mut already_visited = false;
                    for (earlier, previous_universe) in &source.declared[..index] {
                        bounds.poll()?;
                        if previous_universe == universe
                            && source.types.conforms(actual, earlier, bounds, storage)?
                        {
                            already_visited = true;
                            break;
                        }
                    }
                    if !already_visited {
                        receive(actual, universe)?;
                    }
                }
                Ok(())
            })
    }

    /// Check the dynamic type and universe independently of object liveness.
    ///
    /// A domain with no original population membership loan cannot establish
    /// validity, even for an equal declared effective type.
    pub fn admits(
        &self,
        value: &ObjectReference,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<bool>, Stop> {
        let Some(source) = self.source else {
            return Ok(None);
        };
        let actual = value.object_type();
        if !source
            .types
            .conforms(actual, self.target, bounds, storage)?
        {
            return Ok(Some(false));
        }
        for (member, universe) in source.declared {
            bounds.poll()?;
            if universe == value.universe()
                && source.types.conforms(actual, member, bounds, storage)?
            {
                return Ok(Some(true));
            }
        }
        Ok(Some(false))
    }
}

/// Backend-neutral shape nodes in a sealed program's arena.
#[derive(Clone, Debug)]
pub enum Shape<'a> {
    /// Both Boolean values.
    Bool,
    /// Exact native scalar semantics.
    Scalar(ScalarLaw<'a>),
    /// An enum in its original admitted declaration order.
    Tag(&'a EnumShape),
    /// A record or tuple in declaration order.
    Product {
        /// The original nominal declaration.
        declaration: ProductDeclaration<'a>,
        /// Its ordered fields.
        fields: Box<[Field]>,
    },
    /// A sum with exactly one active arm.
    Sum {
        /// The original nominal or built-in sum.
        declaration: SumDeclaration<'a>,
        /// The ordered arm definitions.
        arms: Box<[Arm]>,
    },
    /// Repeated values with checked size and order.
    Seq {
        /// The child shape.
        elem: ShapeId,
        /// The declared cardinality, in the selected profile's units for Text.
        size: Size,
        /// The order and duplicate semantics.
        order: Order,
    },
    /// Unique FR-144 identities with typed values.
    Map {
        /// The key shape.
        key: ShapeId,
        /// The associated value shape.
        val: ShapeId,
        /// The declared cardinality.
        size: Size,
    },
    /// A typed identity in its original population.
    Ref(ReferenceDomain<'a>),
    /// Live objects and their original population keys.
    Population {
        /// The object shape in the same graph.
        object: ShapeId,
        /// The declared capacity.
        cap: Size,
        /// The original population identity.
        key: &'a PopulationId,
        /// The original observed live keys, independently of the population ID.
        observation: Option<PopulationObservation<'a>>,
        /// Field layouts of the concrete object types admitted for the population.
        objects: Box<[PopulationObject<'a>]>,
        /// Original declared relationships involving this population.
        relationships: Box<[PopulationRelationship<'a>]>,
    },
}

/// The sole projection from an Exact value type before its children and
/// checked declaration authorities are joined in the shape arena.
#[derive(Clone, Copy, Debug)]
pub enum ShapeInput<'a> {
    /// A Boolean leaf.
    Bool,
    /// A scalar leaf with its semantic carrier.
    Scalar(ScalarLaw<'a>),
    /// A nominal enum.
    Tag(&'a EnumShape),
    /// An option's exact child type.
    Option(&'a ValueType),
    /// The original composite key, whose declaration supplies fields or arms.
    Composite(&'a NodeKey),
    /// The original collection domain and ordering.
    Collection(&'a CollectionType),
    /// Two original map types and their cardinality.
    Map(&'a MapType),
    /// A native text profile and cardinality.
    Text(TextType),
    /// An unbounded sequence of Unicode scalars.
    String,
    /// An unbounded sequence of octets.
    Bytes,
    /// The recursive JSON sum.
    Json,
    /// The original target type; admission supplies the population identity.
    Ref(&'a EffectiveId),
    /// The original capacity; admission supplies the population and object shape.
    Population(Option<u64>),
}

impl<'a> ShapeInput<'a> {
    /// Project the original Exact type without reclassifying its checked semantics.
    #[implements("FSpec-FR-840-AC-5")]
    pub fn from_exact(value: &'a ValueType) -> Self {
        match value {
            ValueType::Boolean => Self::Bool,
            ValueType::Integer => Self::Scalar(ScalarLaw::Integral(Extent::Mathematical)),
            ValueType::Int(extent) => Self::Scalar(ScalarLaw::Integral(Extent::Finite(extent))),
            ValueType::Rational(domain) => Self::Scalar(ScalarLaw::Fraction(domain)),
            ValueType::Decimal(domain) => Self::Scalar(ScalarLaw::Decimal(domain)),
            ValueType::Float(width) => Self::Scalar(ScalarLaw::Ieee(*width)),
            ValueType::Quantity(unit) => {
                Self::Scalar(ScalarLaw::Quantity(QuantityDomain::Unit(unit)))
            }
            ValueType::CarriedQuantity(carrier) => {
                Self::Scalar(ScalarLaw::Quantity(QuantityDomain::Carrier(carrier)))
            }
            ValueType::BoundedQuantity(domain) => {
                Self::Scalar(ScalarLaw::Quantity(QuantityDomain::Bounded(domain)))
            }
            ValueType::Text(profile) => Self::Text(*profile),
            ValueType::String => Self::String,
            ValueType::Bytes => Self::Bytes,
            ValueType::JsonObject => Self::Json,
            ValueType::ClockReference => Self::Scalar(ScalarLaw::ClockReference),
            ValueType::Uuid => Self::Scalar(ScalarLaw::Uuid),
            ValueType::Timestamp => Self::Scalar(ScalarLaw::Timestamp),
            ValueType::Enum(declaration) => Self::Tag(declaration),
            ValueType::Option(option) => Self::Option(option.payload()),
            ValueType::Composite(declaration) => Self::Composite(declaration),
            ValueType::Collection(domain) => Self::Collection(domain),
            ValueType::Map(domain) => Self::Map(domain),
            ValueType::Reference(target) => Self::Ref(target),
            ValueType::Population(cap) => Self::Population(*cap),
        }
    }
}

impl From<Order> for ShapeFamily {
    fn from(order: Order) -> Self {
        match order {
            Order::Sequence => Self::Sequence,
            Order::Set => Self::Set,
            Order::Bag => Self::Bag,
            Order::OrderedSet => Self::OrderedSet,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_contract_model::exact_fixture as fixture;
    use filament_exact::{IeeeWidth, PathSegment, QuantityCarrier, RoundingMode, TextProfile};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-840-AC-2", "FSpec-FR-840-AC-5")]
    fn reference_admission_checks_concrete_type_and_universe_without_liveness() {
        use filament_exact::ObjectId;

        struct Model {
            base: EffectiveId,
            child: EffectiveId,
        }

        impl ReferenceTypeCatalog for Model {
            fn conforms(
                &self,
                actual: &EffectiveId,
                expected: &EffectiveId,
                bounds: &Bounds,
                _: &StorageBudget,
            ) -> Result<bool, Stop> {
                bounds.poll()?;
                Ok(actual == expected || (actual == &self.child && expected == &self.base))
            }

            fn visit_concrete_types<'a>(
                &'a self,
                bounds: &Bounds,
                _: &StorageBudget,
                visit: &mut dyn FnMut(&'a EffectiveId) -> Result<(), Stop>,
            ) -> Result<bool, Stop> {
                bounds.poll()?;
                visit(&self.base)?;
                bounds.poll()?;
                visit(&self.child)?;
                Ok(true)
            }
        }

        let bounds = fixture::bounds();
        let storage = fixture::storage();
        let node = |name: &str| {
            fixture::node_key("proof-shapes", vec![PathSegment::Text(name.into())], 0).unwrap()
        };
        let model = Model {
            base: fixture::effective(None, fixture::original("proof-shapes", "Base")),
            child: fixture::effective(None, fixture::original("proof-shapes", "Child")),
        };
        let population = PopulationId::construct(node("objects"), &bounds, &storage).unwrap();
        let original = UniverseId::construct(node("original"), &bounds, &storage).unwrap();
        let foreign = UniverseId::construct(node("foreign"), &bounds, &storage).unwrap();
        let declared = [
            (model.base.clone(), original.clone()),
            (model.child.clone(), original.clone()),
        ];
        let make = |universe, dynamic| {
            ObjectReference::construct(
                universe,
                dynamic,
                ObjectId::construct("unresolved-key".into(), &bounds, &storage).unwrap(),
                &bounds,
                &storage,
            )
            .unwrap()
        };
        let domain = ReferenceDomain::project_members(&model.base, &population, &declared, &model);
        let child = ReferenceDomain::project_members(&model.child, &population, &declared, &model);
        assert_eq!(
            child.admits_upcast(&domain, &bounds, &storage).unwrap(),
            Some(true)
        );
        assert_eq!(
            domain.admits_upcast(&child, &bounds, &storage).unwrap(),
            Some(false)
        );
        let foreign_population = PopulationId::construct(node("other"), &bounds, &storage).unwrap();
        let foreign_domain =
            ReferenceDomain::project_members(&model.base, &foreign_population, &declared, &model);
        assert_eq!(
            child
                .admits_upcast(&foreign_domain, &bounds, &storage)
                .unwrap(),
            Some(false)
        );
        assert_eq!(domain.declared_types(), Some(declared.as_slice()));
        let mut ranked = Vec::new();
        assert!(domain
            .visit_concrete_members(&bounds, &storage, |concrete, universe| {
                ranked.push((concrete, universe));
                Ok(())
            })
            .unwrap());
        assert_eq!(
            ranked,
            [(&model.base, &original), (&model.child, &original)]
        );
        let absent = make(original, model.child.clone());
        assert_eq!(
            domain.admits(&absent, &bounds, &storage).unwrap(),
            Some(true)
        );
        assert_eq!(
            domain
                .admits(&make(foreign, model.child.clone()), &bounds, &storage)
                .unwrap(),
            Some(false)
        );
        assert_eq!(
            ReferenceDomain::project(&model.base, &population)
                .admits(&absent, &bounds, &storage)
                .unwrap(),
            None
        );
    }

    #[test]
    #[trace("FSpec-FR-840-AC-5")]
    fn every_exact_descriptor_projects_its_original_semantics() {
        fn node(name: &str) -> NodeKey {
            fixture::node_key("proof-shapes", vec![PathSegment::Text(name.into())], 0).unwrap()
        }

        fn interval() -> IntegerInterval {
            fixture::interval(fixture::integer("-2"), fixture::integer("3")).unwrap()
        }

        fn fraction() -> RationalDomain {
            let denominator =
                fixture::interval(fixture::integer("1"), fixture::integer("3")).unwrap();
            fixture::rational_domain(interval(), denominator).unwrap()
        }

        let ieee = FloatType::exact(IeeeWidth::Binary32);
        let profile = TextType::new(1, 5, TextProfile::Nfc).unwrap();
        let bound = CardinalityBound::new(1, 3).unwrap();
        let reference = fixture::effective(None, fixture::original("proof-shapes", "Object"));
        let variant = fixture::variant(node("Enum"), "one").unwrap();
        let carried = CarriedQuantityType::new(
            UnitId::Declared(node("seconds")),
            QuantityCarrier::Rational(fraction()),
        );
        let quantity_bounds =
            fixture::quantity_bounds(UnitId::Declared(node("seconds")), None, None).unwrap();
        let decimal = fixture::decimal_type(
            fixture::integer("-3"),
            fixture::integer("3"),
            0,
            2,
            RoundingMode::Exact,
        )
        .unwrap();

        macro_rules! check {
            ($value:expr, $expected:pat $(if $predicate:expr)?) => {
                assert!(
                    matches!(ShapeInput::from_exact(&$value), $expected $(if $predicate)?),
                    "projection of {}",
                    stringify!($value),
                );
            };
        }

        check!(ValueType::Boolean, ShapeInput::Bool);
        check!(
            ValueType::Integer,
            ShapeInput::Scalar(ScalarLaw::Integral(Extent::Mathematical))
        );
        check!(
            ValueType::Int(interval()),
            ShapeInput::Scalar(ScalarLaw::Integral(Extent::Finite(domain)))
                if domain.lower() == &fixture::integer("-2")
                    && domain.upper() == &fixture::integer("3")
        );
        check!(
            ValueType::Rational(fraction()),
            ShapeInput::Scalar(ScalarLaw::Fraction(domain))
                if domain.denominator().upper() == &fixture::integer("3")
        );
        check!(
            ValueType::Decimal(decimal),
            ShapeInput::Scalar(ScalarLaw::Decimal(_))
        );
        check!(
            ValueType::Float(ieee),
            ShapeInput::Scalar(ScalarLaw::Ieee(width)) if width == ieee
        );
        check!(
            ValueType::Quantity(UnitId::Declared(node("seconds"))),
            ShapeInput::Scalar(ScalarLaw::Quantity(QuantityDomain::Unit(_)))
        );
        check!(
            fixture::carried_quantity(carried),
            ShapeInput::Scalar(ScalarLaw::Quantity(QuantityDomain::Carrier(domain)))
                if matches!(domain.carrier(), QuantityCarrier::Rational(_))
        );
        check!(
            fixture::bounded_quantity(quantity_bounds),
            ShapeInput::Scalar(ScalarLaw::Quantity(QuantityDomain::Bounded(_)))
        );
        check!(ValueType::Text(profile), ShapeInput::Text(text) if text == profile);
        check!(ValueType::String, ShapeInput::String);
        check!(ValueType::Bytes, ShapeInput::Bytes);
        check!(ValueType::JsonObject, ShapeInput::Json);
        check!(
            ValueType::ClockReference,
            ShapeInput::Scalar(ScalarLaw::ClockReference)
        );
        check!(ValueType::Uuid, ShapeInput::Scalar(ScalarLaw::Uuid));
        check!(
            ValueType::Timestamp,
            ShapeInput::Scalar(ScalarLaw::Timestamp)
        );
        check!(
            ValueType::Enum(fixture::enum_shape(true, [variant])),
            ShapeInput::Tag(declaration) if declaration.is_ordered() && declaration.variants().count() == 1
        );
        check!(
            fixture::option(ValueType::Boolean),
            ShapeInput::Option(ValueType::Boolean)
        );
        check!(
            ValueType::Composite(node("Record")),
            ShapeInput::Composite(_)
        );
        for (kind, order) in [
            (CollectionKind::Sequence, Order::Sequence),
            (CollectionKind::Set, Order::Set),
            (CollectionKind::Bag, Order::Bag),
            (CollectionKind::OrderedSet, Order::OrderedSet),
        ] {
            check!(
                fixture::collection(CollectionType::new(kind, ValueType::Boolean, Some(bound))),
                ShapeInput::Collection(collection) if Order::from(collection.kind()) == order
                    && collection.bound() == Some(bound)
                    && matches!(collection.element(), ValueType::Boolean)
            );
        }
        check!(
            fixture::map(MapType::new(ValueType::String, ValueType::Boolean, Some(bound)).unwrap()),
            ShapeInput::Map(map)
                if map.bound() == Some(bound)
                    && matches!(map.key(), ValueType::String)
                    && matches!(map.values(), ValueType::Boolean)
        );
        let population =
            PopulationId::construct(node("Objects"), &fixture::bounds(), &fixture::storage())
                .unwrap();
        let domain = ReferenceDomain::project(&reference, &population);
        assert!(std::ptr::eq(domain.target(), &reference));
        assert!(std::ptr::eq(domain.population(), &population));
        check!(ValueType::Reference(reference), ShapeInput::Ref(_));
        check!(
            ValueType::Population(Some(2)),
            ShapeInput::Population(Some(2))
        );
    }
}
