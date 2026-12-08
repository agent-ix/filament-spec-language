// SPDX-License-Identifier: AGPL-3.0-or-later
//! The facade's admitted-context entry (FR-394, FR-396, FR-398): a compiled
//! unit's emitted package together with the admitted enum, record, tuple,
//! union and unit tables its check retained.
//!
//! ADR-011 T12, FR-087 and Runtime AD-004 forbid a consumer to build a node
//! key. A consumer that needs the key of an enum declaration or case, of a
//! record, tuple or union declaration and a union's member ids, or the kernel
//! id and conversion relation of a declared unit, compiles through
//! [`compile_admitted`] and looks it up in the
//! [`AdmittedContext`] it returns, by the wire node id the emitted package
//! carries. The context holds the keys the checker minted and nothing else,
//! so a lookup never creates a key; it finds one or refuses.

use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{
    EnumShape, Identifier, Integer, NodeKey, Rational, UnionMember, UnitId, ValueType, VariantId,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{CompositeDeclaration, CompositeShape};
use filament_semantic_value::quantity::{QuantityUnit, UnitTable};
use filament_semantic_value::unit::{NominalUnitForm, NominalUnitNode};
use fsl_foundation::diagnostic::FaultEnvelope;
use fsl_foundation::Code;
use fsl_package::CheckedPackage;
use fsl_semantics::check::wire_id::WireGraph;
use fsl_semantics::check::{CheckedTypeNode, CompositeForm};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::value::nominal_payload::NominalPayload;
use fsl_semantics::CheckedGraph;

use crate::bounds::ReplayLimits;
use crate::compile::{recompile_unit_with_temporal_selections, CompileUnit, CompiledPackage};
use crate::execute::{LimitAboveReader, ReplayRefusal};
use crate::request::StageLimits;
use crate::spine::{CompileRefusal, DependencyInput};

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
#[derive(Clone, Debug, Eq, PartialEq)]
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

/// One admitted record, tuple or union declaration: the id of its `composite_type`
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
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmittedComposite {
    node: NodeKey,
    key: NodeKey,
    qualified_name: Vec<Identifier>,
    shape: AdmittedShape,
}

/// The form of an [`AdmittedComposite`], carrying a union's members so they
/// exist exactly for a union.
#[derive(Clone, Debug, Eq, PartialEq)]
enum AdmittedShape {
    Record,
    Tuple,
    Union(Vec<AdmittedUnionMember>),
}

impl AdmittedComposite {
    /// The id of the declaration's `composite_type` node: the wire node id
    /// [`AdmittedContext::composite_declaration`] finds it by. For a union it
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

    /// The declaration's qualified name.
    pub fn qualified_name(&self) -> &[Identifier] {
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
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmittedDimension {
    node: NodeKey,
    qualified_name: Vec<Identifier>,
    base: bool,
    terms: Vec<(NodeKey, Integer)>,
}

/// One admitted dimension equivalence: its structural node id, the two
/// admitted dimension node ids, and the exact root ratio stated for the
/// first dimension.
#[derive(Clone, Debug, Eq, PartialEq)]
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
#[derive(Clone, Debug, Eq, PartialEq)]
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
    pub fn converts_to(&self, target: &Self) -> bool {
        self.unit.converts_to(&target.unit)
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
    #[error("foreign_declaration: declaration {declaration} is admitted by dependency package {package}")]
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
    #[error("wrong_kind: node {declaration} is admitted by this package but is not a declaration of the looked-up kind")]
    WrongKind {
        /// The declaration id looked up.
        declaration: NodeKey,
    },
}

fn unknown_what(declaration: &NodeKey, case: &Option<Identifier>) -> String {
    match case {
        None => format!("no admitted declaration {declaration} of the looked-up kind"),
        Some(case) => format!(
            "admitted enum declaration {declaration} has no case {}",
            case.as_str()
        ),
    }
}

/// The package context a compile admitted: this package's enum, record,
/// tuple, union, dimension and unit tables and the identity of every enum,
/// record, tuple, union, dimension and unit a dependency admitted.
#[derive(Clone, Debug)]
pub struct AdmittedContext {
    package: LibraryName,
    package_bytes: Box<[u8]>,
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

    /// The exact emitted checked-package bytes admitted by this context,
    /// including its source lock and checked body. A consumer can compare
    /// these with the original package before using any admitted lookup.
    pub fn package_bytes(&self) -> &[u8] {
        &self.package_bytes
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
    /// ascending by `composite_type` node id.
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

/// A unit compiled and emitted, with the context its check admitted.
#[derive(Clone, Debug)]
pub struct AdmittedCompilation {
    package: CompiledPackage,
    context: AdmittedContext,
}

impl AdmittedCompilation {
    /// The emitted package.
    pub fn package(&self) -> &CompiledPackage {
        &self.package
    }

    /// The context the unit's check admitted.
    pub fn context(&self) -> &AdmittedContext {
        &self.context
    }

    /// The emitted package and the admitted context.
    pub fn into_parts(self) -> (CompiledPackage, AdmittedContext) {
        (self.package, self.context)
    }
}

/// A bound that stopped [`compile_admitted`].
#[derive(Debug, thiserror::Error)]
pub enum AdmittedResource {
    /// A stage limit the compile reached (`stage_limit_exceeded`).
    #[error("{0}")]
    StageLimit(Box<CompileRefusal>),
    /// The S1 limit asked for is above the reader limit.
    #[error("invalid-request: the `s1.input_bytes` limit {} is above the reader limit `replay.input_bytes` {}", .0.requested, .0.reader)]
    AboveReader(LimitAboveReader),
}

/// Why [`compile_admitted`] returned no context.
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
    Fault(FaultEnvelope),
}

impl From<ReplayRefusal> for AdmittedRefusal {
    fn from(refusal: ReplayRefusal) -> Self {
        match refusal {
            ReplayRefusal::Recompile { refusal, .. } => classify(*refusal),
            ReplayRefusal::RecompileWithProtocolResults { refusal, .. }
            | ReplayRefusal::RefinementInternals { refusal, .. } => classify(*refusal),
            ReplayRefusal::DependencyInput(refusal) => {
                classify(CompileRefusal::DependencyInput(refusal))
            }
            ReplayRefusal::LimitAboveReader(limit) => {
                Self::Resource(AdmittedResource::AboveReader(limit))
            }
            ReplayRefusal::Fault(fault) => Self::Fault(FaultEnvelope::new(fault)),
            // The compile path raises no replay-only refusal; one here is a
            // broken invariant, not a caller error. Each is named so that a
            // new variant forces a decision.
            ReplayRefusal::ConsumingUse { .. }
            | ReplayRefusal::RuntimeValuePathComparison(_)
            | ReplayRefusal::ValueMaterialization(_)
            | ReplayRefusal::WitnessCodec(_)
            | ReplayRefusal::CertificateRetention { .. }
            | ReplayRefusal::OutputAdmission(_)
            | ReplayRefusal::ReplayMaterializationHostAllocationFailed { .. }
            | ReplayRefusal::ReplayMaterializationReservationSizeOverflow
            | ReplayRefusal::FamilyIncomplete(_)
            | ReplayRefusal::Request(_)
            | ReplayRefusal::Package(_)
            | ReplayRefusal::PackageWithIdentity { .. }
            | ReplayRefusal::PackageEvidence(_)
            | ReplayRefusal::DomainPackages(_)
            | ReplayRefusal::SourceCount(_)
            | ReplayRefusal::PackageSources(_)
            | ReplayRefusal::PackageRead(_)
            | ReplayRefusal::CatalogPackage(_)
            | ReplayRefusal::CatalogUnavailable(_)
            | ReplayRefusal::HostAllocationFailed(_)
            | ReplayRefusal::DependencySources { .. }
            | ReplayRefusal::DependencySelections(_)
            | ReplayRefusal::InvalidPackageName(_)
            | ReplayRefusal::UnknownFunction { .. }
            | ReplayRefusal::UnknownOwner { .. }
            | ReplayRefusal::NotImportable { .. }
            | ReplayRefusal::ImportedFunctionTarget { .. }
            | ReplayRefusal::ClaimOccurrence { .. }
            | ReplayRefusal::UnknownParameter(_)
            | ReplayRefusal::DuplicateArgument(_)
            | ReplayRefusal::UnboundParameter(_)
            | ReplayRefusal::Witness { .. }
            | ReplayRefusal::Input(_)
            | ReplayRefusal::NativePayload { .. }
            | ReplayRefusal::Storage { .. }
            | ReplayRefusal::Supplied(_)
            | ReplayRefusal::UnsupportedHelper(_)
            | ReplayRefusal::Cancelled(_)
            | ReplayRefusal::NotAPredicate { .. }
            | ReplayRefusal::NotAValueFunction { .. }
            | ReplayRefusal::ScalarIdentity(_)
            | ReplayRefusal::ParityBound(_)
            | ReplayRefusal::UnknownOperation { .. }
            | ReplayRefusal::WrongReplayTarget { .. }
            | ReplayRefusal::WrongObservedTemporalTarget { .. }
            | ReplayRefusal::WrongObservedTemporalSource
            | ReplayRefusal::WrongModelGraphEntry
            | ReplayRefusal::ModelGraphMismatch { .. }
            | ReplayRefusal::ModelGraphEvidence { .. }
            | ReplayRefusal::WrongModelGraphSource
            | ReplayRefusal::WrongProtocolAnalysisEntry
            | ReplayRefusal::TargetMismatch { .. }
            | ReplayRefusal::MalformedOperationTarget { .. }
            | ReplayRefusal::AmbiguousOperation { .. }
            | ReplayRefusal::FrameIdentity(_)
            | ReplayRefusal::UnknownClause { .. }
            | ReplayRefusal::UnknownRefinement { .. }
            | ReplayRefusal::RefinementSubject(_)
            | ReplayRefusal::MissingFairnessPremise { .. }
            | ReplayRefusal::ObservedTemporalMismatch { .. }
            | ReplayRefusal::ObservedTemporalInput { .. }
            | ReplayRefusal::ObservedTemporalRefusal(_)
            | ReplayRefusal::ClauseIdentity(_)
            | ReplayRefusal::WrongObservation { .. }
            | ReplayRefusal::Admission(_)
            | ReplayRefusal::UnusedObjectEnvironment
            | ReplayRefusal::UnusedProfileSelections { .. }
            | ReplayRefusal::ForeignReference { .. }
            | ReplayRefusal::UnitBound { .. }
            | ReplayRefusal::ObjectEnvironment(_)
            | ReplayRefusal::ModelTrace(_)
            | ReplayRefusal::HybridTrace(_)
            | ReplayRefusal::HybridCertificate(_)
            | ReplayRefusal::UnfairLasso { .. } => Self::Fault(FaultEnvelope::new(
                InternalFault::new("replay", "compile-refuses-only-compile-refusals"),
            )),
        }
    }
}

fn classify(refusal: CompileRefusal) -> AdmittedRefusal {
    if matches!(
        refusal.code(),
        Code::StageLimitExceeded | Code::ResourceExhausted
    ) {
        AdmittedRefusal::Resource(AdmittedResource::StageLimit(Box::new(refusal)))
    } else {
        AdmittedRefusal::Package(Box::new(refusal))
    }
}

/// Compile `bytes` as [`crate::compile_package`] does and return the emitted
/// package together with the [`AdmittedContext`] its check admitted, the
/// package-bound enum key table a contract generator looks keys up in
/// instead of building them (FR-394).
///
/// The arguments and limits are [`crate::compile_package`]'s.
///
/// # Errors
///
/// [`AdmittedRefusal::Package`] for a unit, library or dependency input that
/// does not compile, [`AdmittedRefusal::Resource`] for a stage limit reached
/// or an S1 limit above the reader limit, and [`AdmittedRefusal::Fault`] for
/// a broken FSL invariant.
pub fn compile_admitted(
    unit: CompileUnit<'_>,
    packages: &ModelPackageInput,
    dependencies: &DependencyInput,
    limits: StageLimits,
    replay_limits: ReplayLimits,
) -> Result<AdmittedCompilation, AdmittedRefusal> {
    compile_admitted_with_temporal_selections(
        unit,
        packages,
        dependencies,
        &[],
        limits,
        replay_limits,
    )
}

/// [`compile_admitted`] with explicit per-declaration temporal clock selections.
pub fn compile_admitted_with_temporal_selections(
    unit: CompileUnit<'_>,
    packages: &ModelPackageInput,
    dependencies: &DependencyInput,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    limits: StageLimits,
    replay_limits: ReplayLimits,
) -> Result<AdmittedCompilation, AdmittedRefusal> {
    let compiled = recompile_unit_with_temporal_selections(
        unit,
        packages,
        dependencies,
        temporal_selections,
        limits,
        replay_limits,
    )?;
    let context = context_of(
        compiled.checked.package(),
        &compiled.package,
        compiled.emitted.package().bytes(),
    )
    .map_err(AdmittedRefusal::Fault)?;
    Ok(AdmittedCompilation {
        package: CompiledPackage::new(compiled.emitted),
        context,
    })
}

pub(crate) fn context_of(
    package: &CheckedPackage,
    name: &LibraryName,
    package_bytes: &[u8],
) -> Result<AdmittedContext, FaultEnvelope> {
    let enums = enum_table(package.graph())?;
    let composites = composite_table(package.graph())?;
    let UnitTables {
        units,
        dimensions,
        table,
    } = unit_tables(package.graph())?;
    let dimension_equivalences = dimension_equivalence_table(package.graph());
    let nodes = package
        .graph()
        .semantic_graph()
        .nodes()
        .map(fsl_semantics::check::SemanticNode::key)
        .chain(units.keys().cloned())
        .chain(dimensions.keys().cloned())
        .collect();
    let mut foreign = BTreeMap::new();
    let mut foreign_composites = BTreeMap::new();
    let mut foreign_units = BTreeMap::new();
    let mut foreign_dimensions = BTreeMap::new();
    let mut visited = BTreeSet::new();
    let mut pending: Vec<_> = package.dependencies().iter().collect();
    while let Some((dependency_name, dependency)) = pending.pop() {
        if !visited.insert(dependency_name.clone()) {
            continue;
        }
        for declaration in enum_table(dependency.graph())?.into_keys() {
            foreign
                .entry(declaration)
                .or_insert_with(|| dependency_name.clone());
        }
        for declaration in composite_table(dependency.graph())?.into_keys() {
            foreign_composites
                .entry(declaration)
                .or_insert_with(|| dependency_name.clone());
        }
        let (unit_keys, dimension_keys) = unit_keys(dependency.graph())?;
        for declaration in unit_keys {
            foreign_units
                .entry(declaration)
                .or_insert_with(|| dependency_name.clone());
        }
        for declaration in dimension_keys {
            foreign_dimensions
                .entry(declaration)
                .or_insert_with(|| dependency_name.clone());
        }
        pending.extend(dependency.dependencies().iter());
    }
    let graph = WireGraph::read_package_bytes(package_bytes)
        .map_err(|_| InternalFault::new("replay", "emitted-node-ids-rebuild-structural-keys"))?;
    Ok(AdmittedContext {
        package: name.clone(),
        graph,
        package_bytes: package_bytes.into(),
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

/// The check's lowered nominal nodes retain the exact ratio and canonical
/// dimension keys that the emitted package carries. Project those admitted
/// facts directly; do not reconstruct keys from source names.
fn dimension_equivalence_table(graph: &CheckedGraph) -> Vec<AdmittedDimensionEquivalence> {
    let mut equivalences = graph
        .semantic_graph()
        .nodes()
        .filter_map(|node| match node.nominal_payload()? {
            NominalPayload::DimensionEquivalence(payload) => Some(AdmittedDimensionEquivalence {
                node: node.key(),
                dimensions: payload.dimensions().clone(),
                root_scale: payload.scale().clone(),
            }),
            _ => None,
        })
        .collect::<Vec<_>>();
    equivalences.sort_by(|left, right| left.node.cmp(&right.node));
    equivalences
}

/// A graph's admitted units and dimensions, and the unit table they came
/// from.
struct UnitTables {
    units: BTreeMap<NodeKey, AdmittedUnit>,
    dimensions: BTreeMap<NodeKey, AdmittedDimension>,
    table: UnitTable,
}

fn qualified_name(segments: &[String]) -> Result<Vec<Identifier>, FaultEnvelope> {
    segments
        .iter()
        .map(|segment| {
            Identifier::new(segment).map_err(|error| {
                crate::fault::with_source("replay", "admitted-unit-names-are-identifiers", error)
            })
        })
        .collect()
}

/// The declared units of `table` and the dimensions they name, walked
/// through the table's nominal nodes to their base dimensions: every unit
/// node, and every dimension node with its nominal terms.
fn declared_nodes(
    table: &UnitTable,
) -> Result<
    (
        Vec<&filament_semantic_value::unit::Unit>,
        Vec<&NominalUnitNode>,
    ),
    InternalFault,
> {
    let named = |key: &NodeKey| {
        table
            .nominal_node(key)
            .ok_or_else(|| InternalFault::new("replay", "every-admitted-unit-has-a-nominal-node"))
    };
    let mut units = Vec::new();
    let mut pending = Vec::new();
    for id in table.ids() {
        if let Some(QuantityUnit::Declared(unit)) = table.get(id) {
            pending.push(unit.dimension_node().clone());
            units.push(&**unit);
        }
    }
    let mut seen = BTreeSet::new();
    let mut dimensions = Vec::new();
    while let Some(key) = pending.pop() {
        let nominal = named(&key)?;
        if !seen.insert(key) {
            continue;
        }
        let NominalUnitForm::Dimension { terms, .. } = &nominal.form else {
            return Err(InternalFault::new(
                "replay",
                "every-admitted-unit-dimension-is-a-dimension",
            ));
        };
        pending.extend(terms.iter().map(|(base, _)| base.clone()));
        dimensions.push(nominal);
    }
    Ok((units, dimensions))
}

/// The unit and dimension node ids of a graph.
type DeclaredKeys = (Vec<NodeKey>, Vec<NodeKey>);

/// The node ids of `graph`'s declared units and the dimensions they name,
/// for a dependency's `Foreign` refusals: no names, no unit values.
fn unit_keys(graph: &CheckedGraph) -> Result<DeclaredKeys, FaultEnvelope> {
    let (units, dimensions) = declared_nodes(graph.scope().types().units())?;
    Ok((
        units.iter().map(|unit| unit.key().clone()).collect(),
        dimensions
            .iter()
            .map(|dimension| dimension.key.clone())
            .collect(),
    ))
}

/// Every declared unit of `graph` and the dimensions they name: the units
/// from the unit table the checked type environment holds (the table the
/// checker resolved `Quantity<u>` against, so each [`AdmittedUnit::id`] is the
/// id the checked signatures carry).
fn unit_tables(graph: &CheckedGraph) -> Result<UnitTables, FaultEnvelope> {
    let table = graph.scope().types().units().clone();
    let (declared, named_dimensions) = declared_nodes(&table)?;
    let mut units = BTreeMap::new();
    for unit in declared {
        let nominal = table.nominal_node(&unit.key()).ok_or_else(|| {
            InternalFault::new("replay", "every-admitted-unit-has-a-nominal-node")
        })?;
        units.insert(
            unit.key().clone(),
            AdmittedUnit {
                node: unit.key().clone(),
                id: unit.id(),
                qualified_name: qualified_name(&nominal.declaration.qualified_declaration)?,
                dimension: unit.dimension_node().clone(),
                unit: QuantityUnit::Declared(Box::new(unit.clone())),
            },
        );
    }
    let mut dimensions = BTreeMap::new();
    for nominal in named_dimensions {
        let NominalUnitForm::Dimension { base, terms } = &nominal.form else {
            continue;
        };
        dimensions.insert(
            nominal.key.clone(),
            AdmittedDimension {
                node: nominal.key.clone(),
                qualified_name: qualified_name(&nominal.declaration.qualified_declaration)?,
                base: *base,
                terms: terms.clone(),
            },
        );
    }
    Ok(UnitTables {
        units,
        dimensions,
        table,
    })
}

/// Every record, tuple and union declaration of `graph`, keyed by its
/// `composite_type` node's id bytes, from the checked type nodes the check
/// minted for the package's admitted composites. A union's members are read
/// from the sealed declaration the checked `TypeEnvironment` holds under the
/// kernel key.
fn composite_table(
    graph: &CheckedGraph,
) -> Result<BTreeMap<NodeKey, AdmittedComposite>, InternalFault> {
    let mut composites = BTreeMap::new();
    for type_node in graph.checked_type_nodes() {
        let (node, key, shape) = match type_node {
            CheckedTypeNode::Composite {
                node,
                declaration,
                form,
            } => match form {
                CompositeForm::Record => (node.clone(), declaration.clone(), AdmittedShape::Record),
                CompositeForm::Tuple => (node.clone(), declaration.clone(), AdmittedShape::Tuple),
                CompositeForm::Union => (
                    node.clone(),
                    declaration.clone(),
                    AdmittedShape::Union(union_members(graph, declaration)?),
                ),
            },
            CheckedTypeNode::Scalar { .. }
            | CheckedTypeNode::BoundedDomain { .. }
            | CheckedTypeNode::Sum { .. } => continue,
        };
        let qualified_name = graph
            .semantic_graph()
            .node(node.clone())
            .and_then(|declared| declared.declaration())
            .ok_or_else(|| {
                InternalFault::new("replay", "every-admitted-composite-has-a-declared-node")
            })?
            .to_vec();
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

/// The members of the sealed union the checked `TypeEnvironment` holds under
/// `key`, each with the `VariantId` of the binding the check sealed it with.
fn union_members(
    graph: &CheckedGraph,
    key: &NodeKey,
) -> Result<Vec<AdmittedUnionMember>, InternalFault> {
    let Some(CompositeShape::Union(declared)) = graph
        .scope()
        .types()
        .composite(key.clone())
        .map(CompositeDeclaration::shape)
    else {
        return Err(InternalFault::new(
            "replay",
            "every-admitted-union-is-in-the-type-environment",
        ));
    };
    declared
        .iter()
        .map(|member| {
            let binding = member
                .member()
                .ok_or_else(|| InternalFault::new("replay", "every-admitted-union-is-sealed"))?;
            Ok(AdmittedUnionMember {
                binding: binding.clone(),
                payload: member.positions().to_vec(),
            })
        })
        .collect()
}

/// Every enum declaration of `graph`, keyed by its declaration node, with
/// each case's member key as the checker admitted it.
fn enum_table(graph: &CheckedGraph) -> Result<BTreeMap<NodeKey, AdmittedEnum>, FaultEnvelope> {
    let identifier = |text: &str| {
        Identifier::new(text).map_err(|error| {
            crate::fault::with_source("replay", "admitted-enum-names-are-identifiers", error)
        })
    };
    let mut enums = BTreeMap::new();
    for binding in graph.scope().enums() {
        let declaration = &binding.declaration;
        let cases = binding
            .members
            .iter()
            .map(|member| {
                Ok(AdmittedEnumCase {
                    case: identifier(member.case())?,
                    key: member.member(),
                    variant: member.variant(),
                })
            })
            .collect::<Result<Vec<_>, FaultEnvelope>>()?;
        let qualified_name = declaration
            .qualified_declaration()
            .iter()
            .map(|name| identifier(name))
            .collect::<Result<Vec<_>, _>>()?;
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
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-090-AC-28")]
    fn invalid_admitted_identifier_keeps_its_concrete_source() {
        let error = qualified_name(&[String::new()]).expect_err("empty name is not an identifier");

        let identity = filament_semantic_value::catalog::InternalFault::new(
            "replay",
            "admitted-unit-names-are-identifiers",
        );
        assert_eq!(error.stage(), identity.stage());
        assert_eq!(error.invariant(), identity.invariant());
        assert_eq!(error.catalog_code(), identity.catalog_code());
        assert_eq!(error.category(), identity.category());
        let source = std::error::Error::source(&error).expect("parser source is retained");
        assert_eq!(
            source.downcast_ref::<filament_exact::InvalidIdentifier>(),
            Some(&filament_exact::InvalidIdentifier)
        );
    }
}
