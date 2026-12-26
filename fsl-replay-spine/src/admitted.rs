// SPDX-License-Identifier: AGPL-3.0-or-later
//! The facade's admitted-context entry (FR-394, FR-396, FR-398): a compiled
//! unit's emitted package together with the admitted enum, record, tuple,
//! union and unit tables its check retained.
//!
//! ADR-011 T12, FR-087 and Runtime AD-004 forbid a consumer to build a node
//! key. A consumer that needs the key of an enum declaration or case, of a
//! record, tuple or union declaration and a union's member ids, or the kernel
//! id and conversion relation of a declared unit, compiles through
//! [`compile_admitted`](crate::compile_admitted) and looks it up in the
//! [`AdmittedContext`] it returns, by the wire node id the emitted package
//! carries. The context holds the keys the checker minted and nothing else,
//! so a lookup never creates a key; it finds one or refuses.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::type_node::{CheckedTypeNode, CompositeForm};
use filament_exact::{
    Bounds, EnumShape, Identifier, Integer, InvalidIdentifier, NodeKey, Rational, SemanticStop,
    Stop, StorageBudget, UnionMember, UnitId, ValueType, VariantId,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{CompositeDeclaration, CompositeShape};
use filament_semantic_value::quantity::{QuantityUnit, UnitTable};
use filament_semantic_value::unit::{NominalUnitForm, NominalUnitNode};
use fsl_foundation::diagnostic::FaultEnvelope;
use fsl_foundation::Code;
use fsl_package_base::wire_id::{
    BoundedWireGraphError, StructuralKeyMaterializationError, WireGraph, WireGraphError,
    WireIdError,
};
use fsl_package_base::CheckedPackage;
use fsl_semantics::check::{Owner, SourceCheckedGraph};
use fsl_semantics::library::LibraryName;
use fsl_semantics::value::nominal_payload::NominalPayload;
use ix_trace_rs::implements;

use crate::limits::spine_limits::LimitAboveReader;
use crate::spine::{CompileRefusal, EmittedUnit, ItemRunOutcome};

/// One case of an admitted enum: its identifier and the key the checker
/// minted for its member node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmittedEnumCase {
    case: Identifier,
    key: NodeKey,
    variant: VariantId,
}

impl AdmittedEnumCase {
    /// The case identifier.
    pub fn case(&self) -> &Identifier {
        &self.case
    }

    /// The admitted key of the case's member node.
    pub fn key(&self) -> &NodeKey {
        &self.key
    }

    /// The `VariantId` the checked [`AdmittedEnum::shape`] holds for the case.
    pub fn variant(&self) -> &VariantId {
        &self.variant
    }
}

/// One admitted enum declaration: its qualified name, ordering and key, and
/// every one of its cases, used or not, in FR-141 canonical order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmittedEnum {
    key: NodeKey,
    qualified_name: Vec<Identifier>,
    ordered: bool,
    shape: EnumShape,
    cases: Vec<AdmittedEnumCase>,
}

impl AdmittedEnum {
    /// The admitted key of the declaration node.
    pub fn key(&self) -> &NodeKey {
        &self.key
    }

    /// The declaration's qualified name.
    pub fn qualified_name(&self) -> &[Identifier] {
        &self.qualified_name
    }

    /// Whether the enum is ordered.
    pub fn is_ordered(&self) -> bool {
        self.ordered
    }

    /// The checked `ValueType::Enum` shape: the ordered flag and the
    /// canonical `VariantId` sequence, one per case in [`Self::cases`] order.
    pub fn shape(&self) -> &EnumShape {
        &self.shape
    }

    /// Every case, in canonical order.
    pub fn cases(&self) -> &[AdmittedEnumCase] {
        &self.cases
    }

    /// The case named `case`.
    pub fn case(&self, case: &Identifier) -> Option<&AdmittedEnumCase> {
        self.cases.iter().find(|admitted| admitted.case == *case)
    }
}

/// Which composite an [`AdmittedComposite`] declaration is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AdmittedCompositeForm {
    /// A record: named fields.
    Record,
    /// A tuple: positions.
    Tuple,
    /// A union: members, each with a payload.
    Union,
}

/// One member of an admitted union: its identifier, the `VariantId` the kernel
/// union value of it carries, and its payload position types.
#[derive(Debug, Eq, PartialEq)]
pub struct AdmittedUnionMember {
    binding: UnionMember,
    payload: Vec<ValueType>,
}

impl AdmittedUnionMember {
    /// The member identifier.
    pub fn identifier(&self) -> &str {
        self.binding.identifier()
    }

    /// The member's `VariantId`: the one the check bound to the member
    /// (FSpec FR-441), which a `UnionMember` of a replayed union value of it
    /// carries and an FSV union declaration names the member by.
    pub fn variant(&self) -> VariantId {
        self.binding.variant().clone()
    }

    /// The sealed binding the check minted for the member: its declaration
    /// is the union's [`AdmittedComposite::node`], and it is what
    /// `TypeEnvironment::seal_union_verified(key, node, bindings)` takes and
    /// what `UnionValue::from_admitted` carries. A consumer clones these in
    /// declared order and builds no key.
    pub fn member(&self) -> &UnionMember {
        &self.binding
    }

    /// The member's payload position types in declared order; empty for a
    /// member without payload. A record, tuple or union position is
    /// `ValueType::Composite` of that declaration's kernel key.
    pub fn payload(&self) -> &[ValueType] {
        &self.payload
    }
}

/// One admitted record, tuple or union declaration: the id of its source or model
/// node, which a lookup takes, and its kernel key, the key the package's
/// checked `TypeEnvironment` gives the declaration and which every
/// `ValueType::Composite` of it and `CompositeDeclaration` of it carries;
/// with its qualified name and its form, and for a union its members in
/// declared order.
///
/// For a record or tuple the replayed values carry `key()` too. A union
/// differs: its types use `key()`, but the checked environment settles it
/// under `node()` (`union_key(key()) == node()`), and every `UnionMember` of
/// its values and every seal of it use `node()`.
#[derive(Debug, Eq, PartialEq)]
pub struct AdmittedComposite {
    node: NodeKey,
    key: NodeKey,
    qualified_name: Vec<String>,
    shape: AdmittedShape,
}

/// The form of an [`AdmittedComposite`], carrying a union's members so they
/// exist exactly for a union.
#[derive(Debug, Eq, PartialEq)]
enum AdmittedShape {
    Record,
    Tuple,
    Union(Vec<AdmittedUnionMember>),
}

impl AdmittedComposite {
    /// The id of the source `composite_type` or selected model declaration,
    /// used by [`AdmittedContext::composite_declaration`]. For a union it
    /// is also the settled key: the `final_key` of `seal_union_verified`, the
    /// declaration of every [`AdmittedUnionMember::member`] and the id a
    /// replay witness names the union by.
    pub fn node(&self) -> &NodeKey {
        &self.node
    }

    /// The declaration's kernel key: the key `CompositeDeclaration::new` and
    /// `ValueType::Composite` take for it, equal to the one FSL's checked
    /// `TypeEnvironment` and replay use. For a union this is the handle of its
    /// types (the `handle` of `seal_union_verified`); its values and members
    /// carry [`Self::node`].
    pub fn key(&self) -> &NodeKey {
        &self.key
    }

    /// The checked display segments. A model artifact can contain a hyphen
    /// even though a source identifier cannot. Use [`Self::node`] for lookup.
    #[implements("FR-396-AC-11")]
    pub fn qualified_name(&self) -> &[String] {
        &self.qualified_name
    }

    /// Whether the declaration is a record, a tuple or a union.
    pub fn form(&self) -> AdmittedCompositeForm {
        match self.shape {
            AdmittedShape::Record => AdmittedCompositeForm::Record,
            AdmittedShape::Tuple => AdmittedCompositeForm::Tuple,
            AdmittedShape::Union(_) => AdmittedCompositeForm::Union,
        }
    }

    /// A union's members in declared order, each with its sealed binding,
    /// `VariantId` and payload; `None` for a record or tuple. A consumer
    /// seals the union with `seal_union_verified(key(), node(), bindings)` over
    /// these bindings. A replay witness names a union by [`Self::node`] and a
    /// member by its identifier.
    pub fn union_members(&self) -> Option<&[AdmittedUnionMember]> {
        match &self.shape {
            AdmittedShape::Union(members) => Some(members),
            AdmittedShape::Record | AdmittedShape::Tuple => None,
        }
    }
}

/// One admitted dimension: the id of its `dimension` node and its qualified
/// name. Dimensions have no kernel id; a unit names its dimension by this
/// node id. The table holds the dimensions an admitted unit names, and the
/// base dimensions those are derived from.
#[derive(Debug, Eq, PartialEq)]
pub struct AdmittedDimension {
    node: NodeKey,
    qualified_name: Vec<Identifier>,
    base: bool,
    terms: Vec<(NodeKey, Integer)>,
}

/// One admitted dimension equivalence: its structural node id, the two
/// admitted dimension node ids, and the exact root ratio stated for the
/// first dimension.
#[derive(Debug, Eq, PartialEq)]
pub struct AdmittedDimensionEquivalence {
    node: NodeKey,
    dimensions: [NodeKey; 2],
    root_scale: Rational,
}

impl AdmittedDimensionEquivalence {
    /// The equivalence node id.
    pub fn node(&self) -> &NodeKey {
        &self.node
    }

    /// The related dimension node ids in canonical order.
    pub fn dimensions(&self) -> &[NodeKey; 2] {
        &self.dimensions
    }

    /// The first dimension's root expressed in the second dimension's root.
    pub fn root_scale(&self) -> &Rational {
        &self.root_scale
    }
}

impl AdmittedDimension {
    /// The id of the dimension's node: the wire node id
    /// [`AdmittedContext::dimension_declaration`] finds it by and
    /// [`AdmittedUnit::dimension`] names it by.
    pub fn node(&self) -> &NodeKey {
        &self.node
    }

    /// The declaration's qualified name.
    pub fn qualified_name(&self) -> &[Identifier] {
        &self.qualified_name
    }

    /// Whether the dimension is a base dimension (`dimension Length;`)
    /// rather than one derived from base dimensions.
    pub fn is_base(&self) -> bool {
        self.base
    }

    /// The base dimensions a derived dimension is made of, each as its node
    /// id and nonzero exponent, ascending by node id. This may be empty for a
    /// base dimension or a dimensionless derived dimension.
    pub fn terms(&self) -> &[(NodeKey, Integer)] {
        &self.terms
    }
}

/// One admitted declared unit: the id of its `unit` node, which a lookup
/// takes, its kernel [`UnitId`], the id every `ValueType::Quantity` of it,
/// every quantity value of it and FSL's own checked `Quantity<u>` carry;
/// with its qualified name, its dimension node and its [`QuantityUnit`].
///
/// The node id and the kernel id are different values. The kernel id is
/// `UnitId::declared` of the node id, a digest under the
/// `filament.checked-semantic-node/v1` label, so the node id's bytes are not the
/// kernel id's bytes: a consumer reads this id and never derives one.
#[derive(Debug, Eq, PartialEq)]
pub struct AdmittedUnit {
    node: NodeKey,
    id: UnitId,
    qualified_name: Vec<Identifier>,
    dimension: NodeKey,
    unit: QuantityUnit,
}

impl AdmittedUnit {
    /// The id of the unit's node: the wire node id
    /// [`AdmittedContext::unit_declaration`] finds it by.
    pub fn node(&self) -> &NodeKey {
        &self.node
    }

    /// The unit's kernel id: the id `ValueType::Quantity` and a kernel
    /// `Quantity` take for it, equal to the one FSL's checked type
    /// environment and replay use.
    pub fn id(&self) -> UnitId {
        self.id.clone()
    }

    /// The declaration's qualified name.
    pub fn qualified_name(&self) -> &[Identifier] {
        &self.qualified_name
    }

    /// The node id of the unit's dimension ([`AdmittedDimension::node`]).
    pub fn dimension(&self) -> &NodeKey {
        &self.dimension
    }

    /// The unit as the kernel's quantity operations take it: its normalized
    /// dimension, canonical root and exact path to it. The `unit` argument
    /// of `filament_semantic_value::quantity::convert_quantity`.
    pub fn quantity_unit(&self) -> &QuantityUnit {
        &self.unit
    }

    /// Whether a quantity of this unit converts to `target`: the kernel's
    /// `converts_to` relation, true exactly when the two units have the same
    /// normalized dimension.
    ///
    /// # Errors
    /// The kernel stop comparing the dimensions under the caller's bounds.
    pub fn converts_to(
        &self,
        target: &Self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<bool, filament_exact::Stop> {
        self.unit.converts_to(&target.unit, bounds, storage)
    }
}

/// Why an [`AdmittedContext`] lookup found no key.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum AdmittedLookupRefusal {
    /// The declaration id names no declaration of the looked-up kind (an
    /// enum for the enum lookups, a record, tuple or union for
    /// [`AdmittedContext::composite_declaration`]) of this package or of any
    /// package it depends on, or the enum declaration has no such case.
    #[error("unknown_declaration: {}", unknown_what(.declaration, .case))]
    Unknown {
        /// The declaration id looked up.
        declaration: NodeKey,
        /// The case looked up, when the lookup named one and the
        /// declaration exists.
        case: Option<Identifier>,
    },
    /// The declaration id names a declaration of the looked-up kind that a
    /// dependency of this package admitted, not this package. Its keys are
    /// that package's.
    #[error("foreign_declaration: declaration {declaration} is admitted by dependency package {package}", declaration = fsl_foundation::identity_text::node_for_message(&.declaration))]
    Foreign {
        /// The declaration id looked up.
        declaration: NodeKey,
        /// The dependency package that admitted it.
        package: LibraryName,
    },
    /// The declaration id names a node this package admitted that is not a
    /// declaration of the looked-up kind (for a record, tuple or union lookup
    /// an enum, a unit, a scalar type, ...; for a unit lookup a dimension, a
    /// record, ...). Only [`AdmittedContext::composite_declaration`],
    /// [`AdmittedContext::unit_declaration`] and
    /// [`AdmittedContext::dimension_declaration`] refuse so; the enum
    /// lookups never do, so an id that is a unit is `Unknown` to
    /// [`AdmittedContext::enum_declaration`].
    #[error("wrong_kind: node {declaration} is admitted by this package but is not a declaration of the looked-up kind", declaration = fsl_foundation::identity_text::node_for_message(&.declaration))]
    WrongKind {
        /// The declaration id looked up.
        declaration: NodeKey,
    },
}

fn unknown_what(declaration: &NodeKey, case: &Option<Identifier>) -> String {
    match case {
        None => format!("no admitted declaration {declaration:?} of the looked-up kind"),
        Some(case) => format!(
            "admitted enum declaration {declaration:?} has no case {}",
            case.as_str()
        ),
    }
}

/// The package context a compile admitted: this package's enum, record,
/// tuple, union, dimension and unit tables and the identity of every enum,
/// record, tuple, union, dimension and unit a dependency admitted.
#[derive(Debug)]
pub struct AdmittedContext {
    package: LibraryName,
    package_bytes: fsl_package_base::EmittedPackage,
    enums: BTreeMap<NodeKey, AdmittedEnum>,
    foreign: BTreeMap<NodeKey, LibraryName>,
    composites: BTreeMap<NodeKey, AdmittedComposite>,
    foreign_composites: BTreeMap<NodeKey, LibraryName>,
    units: BTreeMap<NodeKey, AdmittedUnit>,
    foreign_units: BTreeMap<NodeKey, LibraryName>,
    dimensions: BTreeMap<NodeKey, AdmittedDimension>,
    dimension_equivalences: Vec<AdmittedDimensionEquivalence>,
    foreign_dimensions: BTreeMap<NodeKey, LibraryName>,
    unit_table: UnitTable,
    /// Every node of this package's checked graph, and every declared unit
    /// and dimension (a unit enters the graph only when the package uses
    /// it): the ids a composite, unit or dimension lookup refuses as the
    /// wrong kind when it is not of the looked-up kind.
    nodes: BTreeSet<NodeKey>,
    /// The emitted package's graph, against which a wire id resolves.
    graph: WireGraph,
}

impl AdmittedContext {
    /// The library name of the package whose check admitted this context.
    pub fn package_name(&self) -> &LibraryName {
        &self.package
    }

    /// The emitted package's graph (FR-322 "Operand index segments"): the
    /// structural key of each wire id the package holds, and the wire id of
    /// each key, its operands written as index segments into this graph.
    pub fn wire_graph(&self) -> &WireGraph {
        &self.graph
    }

    /// The exact checked-package bytes admitted by this context.
    pub fn package_bytes(&self) -> &[u8] {
        self.package_bytes.bytes()
    }

    /// Every enum declaration this package admitted, ascending by key.
    pub fn enums(&self) -> impl Iterator<Item = &AdmittedEnum> {
        self.enums.values()
    }

    /// The enum declaration the wire node id `declaration` names.
    ///
    /// # Errors
    ///
    /// [`AdmittedLookupRefusal::Foreign`] when a dependency admitted it,
    /// [`AdmittedLookupRefusal::Unknown`] when no package of the closure did.
    pub fn enum_declaration(
        &self,
        declaration: &NodeKey,
    ) -> Result<&AdmittedEnum, AdmittedLookupRefusal> {
        if let Some(admitted) = self.enums.get(declaration) {
            return Ok(admitted);
        }
        let declaration = declaration.clone();
        Err(match self.foreign.get(&declaration) {
            Some(package) => AdmittedLookupRefusal::Foreign {
                package: package.clone(),
                declaration,
            },
            None => AdmittedLookupRefusal::Unknown {
                declaration,
                case: None,
            },
        })
    }

    /// The case `case` of the enum declaration `declaration` names.
    ///
    /// # Errors
    ///
    /// As [`Self::enum_declaration`]; and [`AdmittedLookupRefusal::Unknown`]
    /// naming the case when the declaration has no such case.
    pub fn enum_case(
        &self,
        declaration: &NodeKey,
        case: &Identifier,
    ) -> Result<&AdmittedEnumCase, AdmittedLookupRefusal> {
        self.enum_declaration(declaration)?
            .case(case)
            .ok_or_else(|| AdmittedLookupRefusal::Unknown {
                declaration: declaration.clone(),
                case: Some(case.clone()),
            })
    }

    /// Every record, tuple and union declaration this package admitted,
    /// ascending by declaration node id.
    pub fn composites(&self) -> impl Iterator<Item = &AdmittedComposite> {
        self.composites.values()
    }

    /// The record, tuple or union declaration the wire node id `declaration`
    /// names.
    ///
    /// # Errors
    ///
    /// [`AdmittedLookupRefusal::Foreign`] when a dependency admitted it as a
    /// record, tuple or union, [`AdmittedLookupRefusal::WrongKind`] when it names
    /// another node of this package, and [`AdmittedLookupRefusal::Unknown`]
    /// otherwise.
    pub fn composite_declaration(
        &self,
        declaration: &NodeKey,
    ) -> Result<&AdmittedComposite, AdmittedLookupRefusal> {
        if let Some(admitted) = self.composites.get(declaration) {
            return Ok(admitted);
        }
        Err(self.refusal(declaration, &self.foreign_composites))
    }

    /// Every unit this package admitted, ascending by node id.
    pub fn units(&self) -> impl Iterator<Item = &AdmittedUnit> {
        self.units.values()
    }

    /// The declared unit the wire node id `declaration` names: its kernel
    /// [`UnitId`], dimension and conversion data (FR-398).
    ///
    /// # Errors
    ///
    /// [`AdmittedLookupRefusal::Foreign`] when a dependency admitted it as a
    /// unit, [`AdmittedLookupRefusal::WrongKind`] when it names another node
    /// of this package (a dimension, a record, ...), and
    /// [`AdmittedLookupRefusal::Unknown`] otherwise.
    pub fn unit_declaration(
        &self,
        declaration: &NodeKey,
    ) -> Result<&AdmittedUnit, AdmittedLookupRefusal> {
        self.units
            .get(declaration)
            .ok_or_else(|| self.refusal(declaration, &self.foreign_units))
    }

    /// Every dimension an admitted unit of this package names, and the base
    /// dimensions those derive from, ascending by node id.
    pub fn dimensions(&self) -> impl Iterator<Item = &AdmittedDimension> {
        self.dimensions.values()
    }

    /// Every admitted dimension equivalence, ascending by node id.
    pub fn dimension_equivalences(&self) -> impl Iterator<Item = &AdmittedDimensionEquivalence> {
        self.dimension_equivalences.iter()
    }

    /// The dimension the wire node id `declaration` names.
    ///
    /// # Errors
    ///
    /// As [`Self::unit_declaration`], for a dimension.
    pub fn dimension_declaration(
        &self,
        declaration: &NodeKey,
    ) -> Result<&AdmittedDimension, AdmittedLookupRefusal> {
        self.dimensions
            .get(declaration)
            .ok_or_else(|| self.refusal(declaration, &self.foreign_dimensions))
    }

    /// The package's unit table: each admitted unit by its kernel id, the
    /// table `filament_semantic_value::quantity::UnitTable::resolve` reads a
    /// quantity's unit from before `convert_quantity` converts it.
    pub fn unit_table(&self) -> &UnitTable {
        &self.unit_table
    }

    /// The refusal for a declaration id none of the looked-up kind's table
    /// holds: `Foreign` when a dependency admitted it (`foreign`),
    /// `WrongKind` when it names another node of this package, else
    /// `Unknown`.
    fn refusal(
        &self,
        declaration: &NodeKey,
        foreign: &BTreeMap<NodeKey, LibraryName>,
    ) -> AdmittedLookupRefusal {
        let declaration = declaration.clone();
        if let Some(package) = foreign.get(&declaration) {
            AdmittedLookupRefusal::Foreign {
                package: package.clone(),
                declaration,
            }
        } else if self.nodes.contains(&declaration) {
            AdmittedLookupRefusal::WrongKind { declaration }
        } else {
            AdmittedLookupRefusal::Unknown {
                declaration,
                case: None,
            }
        }
    }
}

/// A bound that stopped [`compile_admitted`](crate::compile_admitted).
#[derive(Debug, thiserror::Error)]
pub enum AdmittedResource {
    /// A stage limit the compile reached (`stage_limit_exceeded`).
    #[error("{0}")]
    StageLimit(Box<CompileRefusal>),
    /// The S1 limit asked for is above the reader limit.
    #[error("invalid-request: the `s1.input_bytes` limit {} is above the reader limit `replay.input_bytes` {}", .0.requested, .0.reader)]
    AboveReader(LimitAboveReader),
    /// A kernel bound of the caller stopped building the admitted context.
    #[error("a kernel bound stopped building the admitted context")]
    Stopped(Stop),
    /// Reading the emitted package graph reached an identity limit.
    #[error("the emitted package graph reached a limit: {0}")]
    Graph(#[source] Box<WireGraphError>),
}

/// Why [`compile_admitted`](crate::compile_admitted) returned no context.
#[derive(Debug, thiserror::Error)]
pub enum AdmittedRefusal {
    /// The unit, a library or the dependency input does not compile to a
    /// package.
    #[error("the unit does not compile to a package: {0}")]
    Package(Box<CompileRefusal>),
    /// A bound stopped the compile.
    #[error(transparent)]
    Resource(AdmittedResource),
    /// An FSL invariant the compile relies on did not hold.
    #[error("internal fault in {}: {}", .0.stage(), .0.invariant())]
    Fault(#[source] FaultEnvelope),
}

impl From<FaultEnvelope> for AdmittedRefusal {
    fn from(fault: FaultEnvelope) -> Self {
        Self::Fault(fault)
    }
}

impl From<InternalFault> for AdmittedRefusal {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault.into())
    }
}

impl From<Stop> for AdmittedRefusal {
    fn from(stop: Stop) -> Self {
        Self::Resource(AdmittedResource::Stopped(stop))
    }
}

impl EmittedUnit<AdmittedContext> {
    /// The admitted lookup context produced by [`compile_admitted`](crate::compile_admitted).
    pub fn context(&self) -> &AdmittedContext {
        self.context_ref()
    }

    /// Separate an admitted unit from its context.
    pub fn into_parts(self) -> (EmittedUnit<()>, AdmittedContext) {
        self.into_context_parts()
    }
}

impl TryFrom<AdmittedRefusal> for ItemRunOutcome {
    type Error = AdmittedRefusal;

    #[implements("FR-090-AC-28")]
    fn try_from(refusal: AdmittedRefusal) -> Result<Self, Self::Error> {
        match refusal {
            AdmittedRefusal::Fault(fault) => Ok(Self::InternalFault(fault)),
            other => Err(other),
        }
    }
}

#[doc(hidden)]
pub fn classify(refusal: CompileRefusal) -> AdmittedRefusal {
    if matches!(
        refusal.code(),
        Code::StageLimitExceeded | Code::ResourceExhausted
    ) {
        AdmittedRefusal::Resource(AdmittedResource::StageLimit(Box::new(refusal)))
    } else {
        AdmittedRefusal::Package(Box::new(refusal))
    }
}

/// The admitted context of `package`, built under the caller's value bounds
/// and live storage owner. Those owners also fund reading the emitted graph.
///
/// # Errors
///
/// [`AdmittedRefusal::Resource`] for a stop or a graph limit,
/// [`AdmittedRefusal::Fault`] for a broken FSL invariant.
#[doc(hidden)]
pub fn context_of(
    package: &CheckedPackage,
    name: &LibraryName,
    package_bytes: &fsl_package_base::EmittedPackage,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedContext, AdmittedRefusal> {
    bounds.poll()?;
    let exec = (bounds, storage);
    let enums = enum_table(package.checker_record(), exec)?;
    let composites = composite_table(package.checker_record(), exec)?;
    let UnitTables {
        units,
        dimensions,
        table,
    } = unit_tables(package.checker_record(), exec)?;
    let dimension_equivalences = dimension_equivalence_table(package.checker_record(), exec)?;
    let mut nodes = BTreeSet::new();
    for node in package.checker_record().semantic_graph().nodes() {
        bounds.poll()?;
        nodes.insert(node.key());
    }
    for key in units.keys() {
        bounds.poll()?;
        nodes.insert(key.clone());
    }
    for key in dimensions.keys() {
        bounds.poll()?;
        nodes.insert(key.clone());
    }
    let mut foreign = BTreeMap::new();
    let mut foreign_composites = BTreeMap::new();
    let mut foreign_units = BTreeMap::new();
    let mut foreign_dimensions = BTreeMap::new();
    let mut visited = BTreeSet::new();
    let mut pending: Vec<_> = package.dependencies().iter().collect();
    while let Some((dependency_name, dependency)) = pending.pop() {
        bounds.poll()?;
        if !visited.insert(dependency_name.clone()) {
            continue;
        }
        for declaration in enum_table(dependency.checker_record(), exec)?.into_keys() {
            bounds.poll()?;
            foreign
                .entry(declaration)
                .or_insert_with(|| dependency_name.clone());
        }
        for declaration in composite_table(dependency.checker_record(), exec)?.into_keys() {
            bounds.poll()?;
            foreign_composites
                .entry(declaration)
                .or_insert_with(|| dependency_name.clone());
        }
        let (unit_keys, dimension_keys) = unit_keys(dependency.checker_record(), bounds)?;
        for declaration in unit_keys {
            bounds.poll()?;
            foreign_units
                .entry(declaration)
                .or_insert_with(|| dependency_name.clone());
        }
        for declaration in dimension_keys {
            bounds.poll()?;
            foreign_dimensions
                .entry(declaration)
                .or_insert_with(|| dependency_name.clone());
        }
        for child in dependency.dependencies().iter() {
            bounds.poll()?;
            pending.push(child);
        }
    }
    let graph = emitted_graph(package_bytes.bytes(), bounds, storage)?;
    Ok(AdmittedContext {
        package: name.clone(),
        package_bytes: package_bytes.clone(),
        graph,
        enums,
        foreign,
        composites,
        foreign_composites,
        units,
        foreign_units,
        dimensions,
        dimension_equivalences,
        foreign_dimensions,
        unit_table: table,
        nodes,
    })
}

fn emitted_graph(
    bytes: &[u8],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<WireGraph, AdmittedRefusal> {
    WireGraph::read_package_bytes_bounded(bytes, bounds, storage).map_err(|error| match error {
        BoundedWireGraphError::Stop(stop) => stop.into(),
        BoundedWireGraphError::Graph(WireGraphError::Cancelled(cause)) => {
            Stop::Cancelled { cause }.into()
        }
        BoundedWireGraphError::Graph(WireGraphError::Materialization(
            StructuralKeyMaterializationError::Wire(WireIdError::Stopped(stop)),
        )) => stop.into(),
        BoundedWireGraphError::Graph(limit @ WireGraphError::IdentityLimit(_)) => {
            AdmittedRefusal::Resource(AdmittedResource::Graph(Box::new(limit)))
        }
        BoundedWireGraphError::Graph(_) => {
            InternalFault::new("replay", "emitted-node-ids-rebuild-structural-keys").into()
        }
    })
}

/// The caller's value bounds and live storage owner.
type Exec<'a> = (&'a Bounds, &'a StorageBudget);

/// The check's lowered nominal nodes retain the exact ratio and canonical
/// dimension keys that the emitted package carries. Project those admitted
/// facts directly; do not reconstruct keys from source names.
fn dimension_equivalence_table(
    graph: &SourceCheckedGraph,
    (bounds, storage): Exec<'_>,
) -> Result<Vec<AdmittedDimensionEquivalence>, Stop> {
    let mut equivalences = Vec::new();
    for node in graph.semantic_graph().nodes() {
        bounds.poll()?;
        let Some(NominalPayload::DimensionEquivalence(payload)) = node.nominal_payload() else {
            continue;
        };
        equivalences.push(AdmittedDimensionEquivalence {
            node: node.key(),
            dimensions: payload.dimensions().clone(),
            root_scale: payload.scale().checked_copy(bounds, storage)?,
        });
    }
    equivalences.sort_by(|left, right| left.node.cmp(&right.node));
    Ok(equivalences)
}

/// A graph's admitted units and dimensions, and the unit table they came
/// from.
struct UnitTables {
    units: BTreeMap<NodeKey, AdmittedUnit>,
    dimensions: BTreeMap<NodeKey, AdmittedDimension>,
    table: UnitTable,
}

/// `text` as an identifier under the caller's bounds. Text that is no
/// identifier breaks the check's `invariant` (a fault); any other stop of
/// the caller's bounds or storage stays a stop.
fn identifier(
    text: &str,
    invariant: &'static str,
    (bounds, storage): Exec<'_>,
) -> Result<Identifier, AdmittedRefusal> {
    Identifier::construct(text.to_owned(), bounds, storage).map_err(|stop| {
        if stop == Stop::Semantic(SemanticStop::InvalidIdentifier) {
            AdmittedRefusal::Fault(crate::fault::with_source(
                "replay",
                invariant,
                InvalidIdentifier,
            ))
        } else {
            stop.into()
        }
    })
}

/// `segments` as the identifiers of an admitted unit or dimension name.
fn qualified_name(segments: &[String], exec: Exec<'_>) -> Result<Vec<Identifier>, AdmittedRefusal> {
    let mut names = Vec::new();
    for segment in segments {
        names.push(identifier(
            segment,
            "admitted-unit-names-are-identifiers",
            exec,
        )?);
    }
    Ok(names)
}

/// The declared units of `table` and the dimensions they name, walked
/// through the table's nominal nodes to their base dimensions: every unit
/// node, and every dimension node with its nominal terms.
fn declared_nodes<'table>(
    table: &'table UnitTable,
    bounds: &Bounds,
) -> Result<
    (
        Vec<&'table filament_semantic_value::unit::Unit>,
        Vec<&'table NominalUnitNode>,
    ),
    AdmittedRefusal,
> {
    let named = |key: &NodeKey| {
        table
            .nominal_node(key)
            .ok_or_else(|| InternalFault::new("replay", "every-admitted-unit-has-a-nominal-node"))
    };
    let mut units = Vec::new();
    let mut pending = Vec::new();
    for id in table.ids() {
        bounds.poll()?;
        if let Some(QuantityUnit::Declared(unit)) = table.get(id) {
            pending.push(unit.dimension_node().clone());
            units.push(&**unit);
        }
    }
    let mut seen = BTreeSet::new();
    let mut dimensions = Vec::new();
    while let Some(key) = pending.pop() {
        bounds.poll()?;
        let nominal = named(&key)?;
        if !seen.insert(key) {
            continue;
        }
        let NominalUnitForm::Dimension { terms, .. } = &nominal.form else {
            return Err(InternalFault::new(
                "replay",
                "every-admitted-unit-dimension-is-a-dimension",
            )
            .into());
        };
        for (base, _) in terms {
            bounds.poll()?;
            pending.push(base.clone());
        }
        bounds.poll()?;
        dimensions.push(nominal);
    }
    Ok((units, dimensions))
}

/// The unit and dimension node ids of a graph.
type DeclaredKeys = (Vec<NodeKey>, Vec<NodeKey>);

/// The node ids of `graph`'s declared units and the dimensions they name,
/// for a dependency's `Foreign` refusals: no names, no unit values.
fn unit_keys(graph: &SourceCheckedGraph, bounds: &Bounds) -> Result<DeclaredKeys, AdmittedRefusal> {
    let (units, dimensions) = declared_nodes(graph.scope().types().units(), bounds)?;
    let mut unit_keys = Vec::new();
    for unit in units {
        bounds.poll()?;
        unit_keys.push(unit.key().clone());
    }
    let mut dimension_keys = Vec::new();
    for dimension in dimensions {
        bounds.poll()?;
        dimension_keys.push(dimension.key.clone());
    }
    Ok((unit_keys, dimension_keys))
}

/// Every declared unit of `graph` and the dimensions they name: the units
/// from the unit table the checked type environment holds (the table the
/// checker resolved `Quantity<u>` against, so each [`AdmittedUnit::id`] is the
/// id the checked signatures carry).
fn unit_tables(graph: &SourceCheckedGraph, exec: Exec<'_>) -> Result<UnitTables, AdmittedRefusal> {
    let (bounds, storage) = exec;
    let table = graph
        .scope()
        .types()
        .units()
        .checked_copy(bounds, storage)?;
    let (declared, named_dimensions) = declared_nodes(&table, bounds)?;
    let mut units = BTreeMap::new();
    for unit in declared {
        bounds.poll()?;
        let nominal = table.nominal_node(&unit.key()).ok_or_else(|| {
            InternalFault::new("replay", "every-admitted-unit-has-a-nominal-node")
        })?;
        units.insert(
            unit.key().clone(),
            AdmittedUnit {
                node: unit.key().clone(),
                id: unit.id(),
                qualified_name: qualified_name(&nominal.declaration.qualified_declaration, exec)?,
                dimension: unit.dimension_node().clone(),
                unit: declared_unit(&table, unit.id(), exec)?,
            },
        );
    }
    let mut dimensions = BTreeMap::new();
    for nominal in named_dimensions {
        bounds.poll()?;
        let NominalUnitForm::Dimension { base, terms } = &nominal.form else {
            continue;
        };
        let mut copied = Vec::new();
        for (key, exponent) in terms {
            bounds.poll()?;
            copied.push((key.clone(), exponent.checked_copy(bounds, storage)?));
        }
        dimensions.insert(
            nominal.key.clone(),
            AdmittedDimension {
                node: nominal.key.clone(),
                qualified_name: qualified_name(&nominal.declaration.qualified_declaration, exec)?,
                base: *base,
                terms: copied,
            },
        );
    }
    Ok(UnitTables {
        units,
        dimensions,
        table,
    })
}

/// A copy, under the caller's bounds, of the declared unit `id` names in
/// `table`.
fn declared_unit(
    table: &UnitTable,
    id: UnitId,
    (bounds, storage): Exec<'_>,
) -> Result<QuantityUnit, AdmittedRefusal> {
    let unit = table
        .get(id)
        .ok_or_else(|| InternalFault::new("replay", "every-admitted-unit-is-in-its-table"))?;
    Ok(unit.checked_copy(bounds, storage)?)
}

/// Every record, tuple and union declaration of `graph`, keyed by its
/// own semantic node id, from the checked type nodes the check
/// minted for the package's admitted composites. A union's members are read
/// from the sealed declaration the checked `TypeEnvironment` holds under the
/// kernel key.
#[implements("FR-396-AC-2", "FR-396-AC-11")]
fn composite_table(
    graph: &SourceCheckedGraph,
    exec: Exec<'_>,
) -> Result<BTreeMap<NodeKey, AdmittedComposite>, AdmittedRefusal> {
    let mut composites = BTreeMap::new();
    for type_node in graph.checked().checked_type_nodes() {
        exec.0.poll()?;
        let (node, key, shape) = match type_node {
            CheckedTypeNode::Composite {
                node,
                declaration,
                form,
                ..
            } => match form {
                CompositeForm::Record => (node.clone(), declaration.clone(), AdmittedShape::Record),
                CompositeForm::Tuple => (node.clone(), declaration.clone(), AdmittedShape::Tuple),
                CompositeForm::Union => (
                    node.clone(),
                    declaration.clone(),
                    AdmittedShape::Union(union_members(graph, declaration, exec)?),
                ),
            },
            CheckedTypeNode::Scalar { .. }
            | CheckedTypeNode::BoundedDomain { .. }
            | CheckedTypeNode::Sum { .. } => continue,
        };
        let qualified_name = composite_name(graph, &node, &key, exec)?;
        composites.insert(
            node.clone(),
            AdmittedComposite {
                node,
                key,
                qualified_name,
                shape,
            },
        );
    }
    Ok(composites)
}

/// Lowering retains a source declaration's name on its semantic node.
/// For a model declaration it retains the original owner there and the
/// selected name on the checked type. The alias never determines either key.
#[implements("FR-396-AC-11")]
fn composite_name(
    graph: &SourceCheckedGraph,
    node: &NodeKey,
    key: &NodeKey,
    (bounds, storage): Exec<'_>,
) -> Result<Vec<String>, AdmittedRefusal> {
    let missing = || InternalFault::new("replay", "every-admitted-composite-has-a-declared-node");
    let semantic = graph.semantic_graph();
    let declared = semantic.node(node.clone()).ok_or_else(missing)?;
    match (declared.owner(), declared.declaration()) {
        (Some(Owner::Source(_)), Some(name)) => {
            Ok(name.iter().map(|part| part.as_str().to_owned()).collect())
        }
        (Some(Owner::Model(owner)), None)
            if node == key && semantic.composite_node(key) == Some(node) =>
        {
            let composite = graph
                .scope()
                .types()
                .composite(key, bounds, storage)?
                .ok_or_else(missing)?;
            let (alias, artifact) = composite.name().split_once("::").ok_or_else(missing)?;
            let view = graph
                .selected_model_views()
                .get(alias)
                .ok_or_else(missing)?;
            if view.model_selection().identity != owner.identity()
                || fsl_semantics::model::intake::type_identity_segment(
                    owner.identity(),
                    owner.node(),
                ) != Some(artifact)
            {
                return Err(missing().into());
            }
            Ok(vec![alias.to_owned(), artifact.to_owned()])
        }
        _ => Err(missing().into()),
    }
}

/// The members of the sealed union the checked `TypeEnvironment` holds under
/// `key`, each with the `VariantId` of the binding the check sealed it with.
fn union_members(
    graph: &SourceCheckedGraph,
    key: &NodeKey,
    (bounds, storage): Exec<'_>,
) -> Result<Vec<AdmittedUnionMember>, AdmittedRefusal> {
    let Some(CompositeShape::Union(declared)) = graph
        .scope()
        .types()
        .composite(key, bounds, storage)?
        .map(CompositeDeclaration::shape)
    else {
        return Err(InternalFault::new(
            "replay",
            "every-admitted-union-is-in-the-type-environment",
        )
        .into());
    };
    let mut members = Vec::new();
    for member in declared {
        bounds.poll()?;
        let binding = member
            .member()
            .ok_or_else(|| InternalFault::new("replay", "every-admitted-union-is-sealed"))?;
        let mut payload = Vec::new();
        for position in member.positions() {
            bounds.poll()?;
            payload.push(position.checked_copy(bounds, storage)?);
        }
        members.push(AdmittedUnionMember {
            binding: binding.clone(),
            payload,
        });
    }
    Ok(members)
}

/// Every enum declaration of `graph`, keyed by its declaration node, with
/// each case's member key as the checker admitted it.
fn enum_table(
    graph: &SourceCheckedGraph,
    exec: Exec<'_>,
) -> Result<BTreeMap<NodeKey, AdmittedEnum>, AdmittedRefusal> {
    let invariant = "admitted-enum-names-are-identifiers";
    let mut enums = BTreeMap::new();
    for binding in graph.scope().enums() {
        exec.0.poll()?;
        let declaration = &binding.declaration;
        let mut cases = Vec::new();
        for member in &binding.members {
            cases.push(AdmittedEnumCase {
                case: identifier(member.case(), invariant, exec)?,
                key: member.member(),
                variant: member.variant(),
            });
        }
        let mut qualified_name = Vec::new();
        for name in declaration.qualified_declaration() {
            qualified_name.push(identifier(name, invariant, exec)?);
        }
        enums.insert(
            declaration.key(),
            AdmittedEnum {
                key: declaration.key(),
                qualified_name,
                ordered: declaration.declaration().is_ordered(),
                shape: binding.shape(),
                cases,
            },
        );
    }
    Ok(enums)
}

#[cfg(test)]
mod tests {
    use super::qualified_name;
    use fsl_foundation::diagnostic::FaultEnvelope;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-090-AC-28")]
    fn invalid_admitted_identifier_keeps_its_concrete_source() {
        let bounds = crate::route::test_bounds();
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 20);
        let error = qualified_name(&[String::new()], (&bounds, &storage))
            .expect_err("empty name is not an identifier");

        let identity = filament_semantic_value::catalog::InternalFault::new(
            "replay",
            "admitted-unit-names-are-identifiers",
        );
        let fault = std::error::Error::source(&error).expect("fault envelope is exposed");
        assert!(fault.is::<FaultEnvelope>());
        let fault = fault
            .downcast_ref::<FaultEnvelope>()
            .expect("fault envelope type");
        assert_eq!(fault.stage(), identity.stage());
        assert_eq!(fault.invariant(), identity.invariant());
        assert_eq!(fault.catalog_code(), identity.catalog_code());
        assert_eq!(fault.category(), identity.category());
        let source = std::error::Error::source(fault).expect("parser source is retained");
        assert_eq!(
            source.downcast_ref::<filament_exact::InvalidIdentifier>(),
            Some(&filament_exact::InvalidIdentifier)
        );
    }
}
