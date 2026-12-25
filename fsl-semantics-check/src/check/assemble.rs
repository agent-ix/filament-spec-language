// SPDX-License-Identifier: AGPL-3.0-or-later
//! The FR-091 forms assembler, the entry of E3 (ADR-011 §2.1 E3 owner: FSL
//! `check`): it turns the S2 parsed unit of one source into the
//! [`PackageDeclarations`] value [`PackageDeclarations::check`] consumes.
//!
//! It reads the parsed unit only: no `fsl_cst` type, no source text and no
//! token text (ADR-011 §3 FB-01, FR-091-AC-20). It resolves every type form
//! of the unit to a kernel `ValueType` (the E3 name-binding phase, ADR-011
//! §1; ADR-013 O-11), each `using` alias to one of the unit's profile
//! selections, and gives each declared record and tuple the handle its
//! `ValueType::Composite` names, minted here over the unit's
//! `SourceOwner` (FB-13: only `check` mints). A refusal carries every
//! error found, each with its typed cause and the span it concerns, and no
//! partial output (ADR-011 §2.3 E3).
//!
//! Each `model M = "<identity>"` declaration names a domain
//! package I1 admitted (`model::intake::admit_unit`, FR-056): its object
//! types are named `M::T`, `T` the type's artifact id, and resolve to
//! `ValueType::Reference` of their effective identity. The package's
//! `TypeEnvironment` declares them with their supertypes, and its `models`
//! carries each admitted domain package for `check` to key model nodes
//! against (FR-094).
//!
//! An enum declaration is admitted here as an [`EnumBinding`]: `check` mints
//! its declaration key and each member's key under the package's structural
//! path (FB-13) and admits them with
//! `AdmittedEnumDeclaration::admit` and `admit_member` (FR-091 "Enum declarations").
//! A predicate is a function of kind `Predicate` and assembles as a function.

use filament_checked::node::AuthoredBound;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use filament_exact::{
    Bounds, CardinalityBound, CarriedQuantityType, CollectionKind, CollectionType, EffectiveId,
    EnumShape, FloatType, IeeeWidth, Integer, IntegerInterval, LimitKind, Needed, NodeKey,
    PhysicalStop, Presence, QuantityCarrier, RoundingMode, Stop, StorageBox, StorageBudget,
    ValueType,
};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_forms::{
    AliasForm, BuiltinType, DeclarationForm, DeclaredName, DimensionEquivalenceForm, DimensionForm,
    EnumForm, ExprNode, Expression, FunctionDeclaration, ObjectMemberForm, OperationBodyForm,
    ParsedUnit, PopulationBoundForm, RecordFieldForm, StateClauseForm, TerminalDeclarationForm,
    TerminalDeclarationKind, TimeInvariantForm, TimeSourceForm, TypeForm, TypeFormHead, UnitForm,
    UrgentForm,
};
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::{Code, Setting, SettingLimits, Span};
use ix_trace_rs::implements;

use super::check::{
    EnumBinding, ModelRecords, PackageDeclarations, ResolvedSignature, VariantTypeDeclaration,
};
use super::check::{UntypedKind, UntypedMember};
use super::declaration_copy;
use super::layer::LayerAdmission;
use super::lowering::{strongly_connected, AdmittedModel};
use super::model_gate::{self, ModelGateRefusal};
use super::model_spelling::{package_names, ModelName, ModelSpellings, PackageNames, Spelled};
use super::node_key::{NodeKeyRefusal, SourceOwner};
use super::operation_body::OperationBodyDeclaration;
use super::operation_clause::OperationClauseDeclaration;
use super::refusal::{AliasKind, TimedConstruct};
use super::state_clause::{population_of, AttemptDeclaration, StateClauseDeclaration};
use super::state_graph_claim::StateGraphDeclaration;
use super::terminal::{TerminalClauseDeclaration, TerminalClauseKind};
use super::type_form::{
    is_native_scalar_name, parse_rounding_mode, resolve_form, TypeFormError, TypeFormFault,
    TypeNames,
};
use super::type_invariant::TypeInvariantDeclaration;
use crate::library::{ImportView, LibraryName};
use crate::model::key::model_declaration_key;
use filament_checked::model::type_invariant::TypeSlot;
use std::sync::Arc;

mod equivalence;
mod refusal;
mod source_spellings;
mod units;

pub use refusal::AssemblyRefusal;
pub(crate) use units::{package_dimension, package_unit_key};

pub use equivalence::{
    DimensionEquivalence, EquivalenceClasses, EquivalenceFault, EquivalenceRetained,
};

use super::exact_ops::Exact;
use super::navigation::{EndDeclaration, RelationshipDeclaration, Relationships};
use super::SourceCheckedGraph;
use super::{HybridClaimDeclaration, HybridDeclaration, RefinementDeclaration};
use crate::model::accounting::NormalizationSteps;
use crate::model::domain_package::{
    unaliased, AliasTypeRecord, DomainPackage, DomainPackageRecord, FieldMemberRecord,
    MapTypeRecord, Multiplicity, NativeValueType, OperationMemberRecord, OptionTypeRecord,
    RelationshipEnd, ScalarValueDomain, SequenceTypeRecord, ValueTypeRef,
};
use crate::model::intake::{
    member_identity_name, type_identity_segment, SelectedModel, SelectedModels, SelectedModelsParts,
};
use crate::model::normalize::EffectiveView;
use crate::model::variant_declaration::{variant_type_declarations, VariantTypeFault};
use crate::value::enumeration::{
    AdmittedEnumDeclaration, EnumDeclarationPreimage, EnumMemberPreimage,
};
use crate::value::environment_stage::stage_limit;
use crate::value::layer::{HeaderLayer, LayerForm};
use crate::value::member::TypeArgumentAlias;
use crate::value::semantic_node::{NominalRefusal, OwnerSelection};
use filament_checked::construct;
use filament_checked::key::DeclarationKey;
use filament_checked::model::operation::{OperationDeclaration, OperationLookup, OperationTable};
use filament_exact::UnitId;
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, DeclarationCause, EnvironmentError, EnvironmentFailure,
    FieldDeclaration, FieldRef, InvalidDeclaration, ObjectTypeDeclaration, TypeEnvironment,
    TypeEnvironmentLimits, UnionMemberDeclaration,
};
use filament_semantic_value::semantic_node::{IdentityRefusal, InvalidSemanticGraph};
use fsl_foundation::selection::{AuthoredProfileSelection, SourceSelections};
use units::Assembled;

/// What one assembly run carries besides its inputs: the caller's [`Cancel`]
/// handle and the accepted execution points keyed by exact authored
/// state-clause name (FR-104-AC-15).
pub struct AssemblyRun<'a> {
    /// The caller's value limits and cancellation handle, polled at every
    /// type-environment step.
    pub bounds: &'a Bounds,
    /// The live storage owner every type-environment reservation draws on.
    pub storage: &'a StorageBudget,
    /// Accepted execution points by state-clause name.
    pub execution_points: BTreeMap<String, crate::value::member::AcceptedPoint>,
}

/// The sources an assembly reads: the primary source that owns the package,
/// every admitted source, and the source that owns each declaration when
/// several units were combined.
struct SourceUnits {
    form_sources: Vec<RawSourceRef>,
    primary: RawSourceRef,
    sources: Vec<RawSourceRef>,
    source_owners: BTreeMap<String, RawSourceRef>,
    authoring: Option<super::AuthoringObservation>,
}

/// The explicit limits the assembler takes (ADR-011 §2.3 Limits).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AssemblyLimits {
    /// The largest scale `s` of a `decimal(c, s)` exact number the
    /// assembler forms `10^s` for (FR-091 "Dimension and unit
    /// declarations").
    pub decimal_scale: u64,
    /// The written-scale limits on `decimal(c, s)` literals the checker
    /// applies (`s3.decimal_literal_scale`, `s3.decimal_literal_scale_total`;
    /// FR-093 "Decimal constructors"). They travel with the assembly limits
    /// because the assembled `PackageDeclarations` carries them to `check`.
    pub decimal_literal: super::DecimalLiteralLimits,
    /// The type-environment ceilings the unit's records, tuples and object
    /// types are admitted under (FR-082).
    pub environment: TypeEnvironmentLimits,
    /// The byte limit every node identity of the unit encodes under, from
    /// assembly through checking (`identity.input_bytes`, FR-259).
    pub identity: IdentityLimits,
}

/// FR-255: the assembler's own `s3.decimal_scale` and the type-environment
/// settings of its `environment`.
impl SettingLimits for AssemblyLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        let mut bounds = vec![
            (Setting::S3DecimalScale, self.decimal_scale),
            (Setting::S3DecimalLiteralScale, self.decimal_literal.scale),
            (
                Setting::S3DecimalLiteralScaleTotal,
                self.decimal_literal.total,
            ),
        ];
        bounds.extend(super::environment_bounds(&self.environment));
        bounds.extend(self.identity.bounds());
        bounds
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        match setting {
            Setting::S3DecimalScale => {
                self.decimal_scale = bound;
                true
            }
            Setting::S3DecimalLiteralScale => {
                self.decimal_literal.scale = bound;
                true
            }
            Setting::S3DecimalLiteralScaleTotal => {
                self.decimal_literal.total = bound;
                true
            }
            _ => {
                self.identity.set_bound(setting, bound)
                    || super::set_environment_bound(&mut self.environment, setting, bound)
            }
        }
    }
}

/// The default of `environment.ancestor_steps` and `environment.steps` (FR-255).
const DEFAULT_ENVIRONMENT_STEPS: u64 = 16_777_216;

/// The default decimal-scale bound (FR-091).
pub const DEFAULT_DECIMAL_SCALE: u64 = 4096;

impl Default for AssemblyLimits {
    fn default() -> Self {
        Self {
            decimal_scale: DEFAULT_DECIMAL_SCALE,
            decimal_literal: super::DecimalLiteralLimits::default(),
            // FR-255's published default, 16777216 edges and units.
            environment: TypeEnvironmentLimits {
                ancestor_steps: DEFAULT_ENVIRONMENT_STEPS,
            },
            identity: IdentityLimits::default(),
        }
    }
}

/// Which unit-graph topology check refused (FR-091 "Dimension and unit
/// declarations").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TopologyFault {
    /// A unit target names no local or imported unit (row 2).
    UnknownTarget,
    /// A unit whose scale is zero.
    ZeroScale,
    /// A targetless unit whose scale is not one or whose offset is not
    /// zero.
    NonIdentityRoot,
    /// A unit whose target has a different dimension.
    CrossDimensionTarget,
    /// A dimension whose units have two targetless roots.
    TwoRoots,
    /// A unit target chain is cyclic (row 6).
    TargetCycle,
}

/// One typed value retained by a unit-graph refusal (FR-091 "Topology error
/// fields").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TopologyRetained {
    /// A declared unit, with its nominal node key when it is already fixed.
    Unit {
        /// The unit's declared name or fixed model identity.
        name: String,
        /// Its structural node key when the node is already fixed.
        key: Option<NodeKey>,
    },
    /// A declared dimension, with its nominal node key when it is already fixed.
    Dimension {
        /// The dimension's declared name or fixed model identity.
        name: String,
        /// Its structural node key when the node is already fixed.
        key: Option<NodeKey>,
    },
    /// A target name exactly as written.
    TargetName(String),
    /// A unit's reduced scale.
    Scale(StorageBox<filament_exact::Rational>),
    /// A unit's reduced offset.
    Offset(StorageBox<filament_exact::Rational>),
    /// A retained cycle edge, in the order required by FR-142.
    Edge {
        /// The declaring unit.
        from: String,
        /// The target unit.
        to: String,
    },
}

/// Why a source `object` declaration is refused beyond a missing or ambiguous
/// name (FR-569 "Declaration checks").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SourceObjectFault {
    /// An `extends` entry names a model type, or a source declaration that is
    /// no object type.
    NotAnObjectType {
        /// The entry as written.
        name: String,
    },
    /// `deletes p` names a parameter that is no `Reference`.
    NotAReference {
        /// The parameter as written.
        name: String,
    },
    /// A field, parameter or result type the source object model does not
    /// represent.
    UnsupportedType,
    /// A field or operation that the object type neither declares nor
    /// inherits: an `identity` name, a `modifies` field or a `redefines`
    /// member.
    MissingMember {
        /// The member as written.
        name: String,
    },
    /// `extends` entries that lead back to the type: each edge as
    /// `(subtype, supertype)`.
    SupertypeCycle {
        /// The edges of the cycle, sorted.
        edges: Vec<(String, String)>,
    },
    /// A context written `Alias::name` whose first segment is a model alias:
    /// a context names `Alias::Type` or a source `Type`.
    ModelAliasAsType {
        /// The model alias as written.
        alias: String,
    },
    /// Normalizing the source objects as a domain package refused.
    Normalization(Box<crate::model::normalize::ModelRefusal>),
    /// Normalizing the source objects as a domain package reached a limit.
    Limit(fsl_foundation::stop_record::StopRecord),
}

/// Why the assembler refused one part of a unit (FR-091 "The assembler
/// refuses in these cases").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AssemblyCause {
    /// A header's integer-division law conflicts with another selected law.
    Profile(Box<super::ProfileRefusal>),
    /// The aggregate assembler was given no admitted source units.
    EmptyUnitList,
    /// A source object declaration the assembler refuses (FR-569).
    SourceObject(SourceObjectFault),
    /// A qualified type name names no declaration of the unit and nothing
    /// in an admitted domain package.
    UnresolvedTypeName {
        /// The name as written.
        name: String,
    },
    /// A bare unit name that the compiling unit does not declare (FR-505-AC-12).
    /// It never resolves to a unit of a selected package, even when exactly
    /// one declares it.
    UnresolvedUnitName {
        /// The name as written.
        name: String,
        /// The identities of every selected package that declares a unit of
        /// that name, in the order the unit's `model` declarations select
        /// them; empty when none does.
        packages: Vec<String>,
    },
    /// A qualified type name names more than one declaration of the unit
    /// (ADR-013 O-11).
    AmbiguousTypeName {
        /// The name as written.
        name: String,
        /// The span of each candidate declaration's name.
        candidates: Vec<Span>,
        /// Whether the native type of this spelling is also a candidate: it
        /// has no declaration span, so it is not among `candidates`
        /// (FR-091 "Ambiguous type name").
        native: bool,
    },
    /// A built-in constructor's declared bounds are rejected by its value
    /// type, with that value type's own cause.
    IllFormedBounds(TypeFormFault),
    /// An alias's resolution reaches that alias again.
    AliasCycle {
        /// The cycle's dependency edges, `(alias, alias it names)`.
        edges: Vec<(String, String)>,
    },
    /// A `using` alias names no profile selection of the unit.
    UndeclaredAlias {
        /// The alias as written.
        alias: String,
    },
    /// The unit declares one selection alias more than once.
    DuplicateAlias {
        /// The alias.
        alias: String,
        /// The span of each selection declaring it.
        spans: Vec<Span>,
    },
    /// The unit's records and tuples are not an admitted declaration set
    /// (FR-143): a duplicate field name, an ill-typed member, or a
    /// recursion the rule refuses.
    InvalidTypeDeclaration(InvalidDeclaration),
    /// Admitting the unit's records and tuples reached a
    /// `TypeEnvironmentLimits` ceiling (FR-082, ADR-014 B-3).
    TypeLimit(LimitExceeded),
    /// The bounded kernel stopped an admission: cancellation, a value limit,
    /// a storage bound or a failed or unrepresentable reservation.
    Stopped(Stop),
    /// A declared type's handle could not be encoded: a broken invariant,
    /// never a property of the source.
    Handle(NodeKeyRefusal),
    /// A name is declared by more than one dimension form, or by more than
    /// one unit form.
    DuplicateQuantityName {
        /// The name.
        name: String,
        /// The span of each declaration.
        spans: Vec<Span>,
    },
    /// A dimension term or a unit's `:` name names no dimension form, or a
    /// unit's target names no unit form.
    UnresolvedQuantityName {
        /// The name as written.
        name: String,
    },
    /// A dimension term names no local or imported dimension.
    UnresolvedDimensionTerm {
        /// The dimension that owns the term.
        dimension: String,
        /// The term name as written.
        term: String,
    },
    /// A model member's `typeRef` names no unit in the compiling unit.
    UnresolvedModelQuantityType {
        /// The unit name as written.
        name: String,
        /// The field, parameter or operation identity carrying the type.
        member_identity: String,
        /// The typed member path, such as `Operation.params[0].typeRef`.
        member_path: String,
    },
    /// A dimension reaches itself through derived dimensions.
    QuantityCycle {
        /// The cycle's dependency edges, `(declaration, declaration it
        /// names)`.
        edges: Vec<(String, String)>,
    },
    /// An exact number `rational(n, 0)`.
    ZeroDenominator,
    /// A `decimal(c, s)` whose scale `s` is above the assembler's bound.
    /// A `decimal(c, s)` whose scale `s` is above
    /// [`AssemblyLimits::decimal_scale`] (`s3.decimal_scale`); `actual` is
    /// `u128::MAX` when the scale does not fit a `u64`.
    DecimalScaleLimit(LimitExceeded),
    /// A dimension equivalence refused past name resolution (FSpec FR-142
    /// "Dimension equivalence" steps 3 to 7), naming what it retains.
    DimensionEquivalence {
        /// Which step refused.
        fault: EquivalenceFault,
        /// The declarations, units, dimensions or values the step retains.
        retained: Vec<EquivalenceRetained>,
    },
    /// FR-142's base-dimension rule: a base dimension with no unit, here or
    /// in the package that declares it, that a local unit's dimension
    /// carries in its normalized map.
    UnanchoredBaseDimension {
        /// The base dimension: a source dimension's name, or a package
        /// dimension's FCD identity.
        dimension: String,
        /// The first local unit, in source order, whose dimension carries
        /// it.
        unit: String,
    },
    /// A unit-graph topology error, retaining the typed values it concerns.
    UnitGraphTopology {
        /// Which check refused.
        fault: TopologyFault,
        /// The typed values retained by this refusal.
        retained: Vec<TopologyRetained>,
    },
    /// An enum names one case more than once.
    DuplicateEnumMember {
        /// The enum's declared name.
        enumeration: String,
        /// The case.
        case: String,
        /// The span of each member declaring the case.
        spans: Vec<Span>,
    },
    /// A preimage constructor, `AdmittedEnumDeclaration::admit` or `admit_member`
    /// refused a form the checks above admitted: a broken invariant of
    /// `check`, never a property of the source.
    NominalAdmission(InvalidSemanticGraph),
    /// Admitted dimension classes could not be projected onto their own
    /// unit graph: an invariant of assembly, not a source-language refusal.
    DimensionClassProjection(filament_semantic_value::unit::DimensionEquivalenceRefusal),
    /// A type position names a declaration of an imported library
    /// (`a::R` for an import qualifier `a`): an imported name stands only
    /// as a callee (ADR-015 D-5; `ill_typed`/`operator-ineligible`).
    ImportedTypeName {
        /// The qualified name as written.
        name: String,
    },
    /// An `import` declaration has no admitted import: the S4 source
    /// resolution admitted no library for its identity, so E3 refuses it
    /// rather than drop it from the package (ADR-011 §2.4, ADR-015 D-1,
    /// FR-307 `missing-selection`).
    UnsuppliedImport {
        /// The library identity the import names.
        identity: String,
    },
    /// A `model` declaration names no domain package admitted at I1.
    UnadmittedModel {
        /// The declaration's alias.
        alias: String,
    },
    /// An admitted domain package's object type has no artifact id or no
    /// effective identity in its view: a broken invariant of I1, never a
    /// property of the source.
    ModelType {
        /// The declaration's alias.
        alias: String,
        /// The object type's IR node identity.
        node: String,
    },
    /// An admitted domain package's record has no type environment form
    /// yet: a record value type, a systems part, port or allocation, or a
    /// field whose value type or multiplicity no kernel type represents.
    /// (FR-103: an operation is no longer refused here -- see
    /// `model_operation`.)
    UnsupportedModelMember {
        /// The declaration's alias.
        alias: String,
        /// The record's IR node identity.
        node: String,
    },
    /// A `pre` or `post` state clause's operation names no operation of its
    /// context type's effective view (FR-104, FR-103).
    UnresolvedOperation {
        /// The context type as written, `M::T`.
        context: String,
        /// The operation name as written.
        operation: String,
    },
    /// A `pre` or `post` state clause's operation names operations of
    /// several of its context type's ancestors, none more derived than the
    /// others (FR-103's effective view).
    AmbiguousOperation {
        /// The context type as written, `M::T`.
        context: String,
        /// The operation name as written.
        operation: String,
    },
    /// Two unit `operation-body` declarations resolve to one operation's
    /// `DeclarationKey` (FR-302: exactly one executable body per key).
    DuplicateOperationBody {
        /// The operation both bodies resolve to.
        operation: DeclarationKey,
        /// The span of each body's declaration, in source order.
        bodies: Vec<Span>,
    },
    /// Two state-graph claims of the unit share a name (FR-165). Located at
    /// the second.
    DuplicateStateGraphClaim {
        /// The claim name.
        name: String,
        /// The span of the first claim's name.
        first: Span,
    },
    /// A state-graph claim's `over` type is not an object type of an admitted
    /// domain package (a builtin, collection or population type). Located at
    /// the type.
    OverNotObjectType {
        /// The claim name.
        claim: String,
    },
    /// A `bound` declaration names a model alias that is no `model`
    /// declaration of the unit, or a population its domain package does not
    /// declare (FR-380 "The declaration").
    UnresolvedPopulationBound {
        /// The alias or population name as written.
        name: String,
    },
    /// A `bound` declaration's label is another bound's, a clause's or a
    /// function's, or two `bound` declarations name one population (FR-380
    /// "The declaration"). `name` is the shared label or the population
    /// as `M::p`.
    AmbiguousPopulationBound {
        /// The shared label, or the population as `M::p`.
        name: String,
        /// The span of each declaration's name, in source order.
        spans: Vec<Span>,
    },
    /// A state clause's context type (or the type declaring its operation)
    /// is a member type of two or more populations, so its extent cannot
    /// name exactly one (FR-104 "Requirements").
    AmbiguousPopulation {
        /// The context type as written, `M::T`.
        context: String,
        /// The populations, in ascending `DeclarationKey` order.
        populations: Vec<DeclarationKey>,
    },
    /// A `terminal` declaration's `on` alias is no `model` declaration of
    /// the unit (FR-124).
    UnresolvedTerminalModel {
        /// The alias as written.
        alias: String,
    },
    /// A `terminal when` declaration's populations cover no single object
    /// type for the predicate's `self` to range over (FR-124).
    UnresolvedTerminalState {
        /// The model alias.
        model: String,
    },
    /// A `terminal when` declaration's model has populations of several
    /// object types, so the predicate's `self` is not one type (FR-124).
    AmbiguousTerminalState {
        /// The model alias.
        model: String,
    },
    /// A second `terminal` declaration for one model alias (FR-124).
    AmbiguousTerminal {
        /// The model alias.
        model: String,
        /// The span of each declaration for the alias, in source order.
        spans: Vec<Span>,
    },
    /// A declaration whose `using` alias names a header profile resolved to
    /// `layer` writes a form outside the admitted-form set of that layer's
    /// `requires` closure (FR-110 "Layer selection"):
    /// `unsupported_construct`/`declaration-form` or `expression-form`.
    UnsupportedLayerForm {
        /// The selected layer.
        layer: HeaderLayer,
        /// The form outside its admitted-form set.
        form: LayerForm,
    },
    /// A model construct in a unit whose header does not select
    /// `filament.model.complete/v1` (FR-361): `unsupported_construct`/
    /// `declaration-form` or `expression-form`.
    UnselectedModelConstruct(ModelGateRefusal),
    /// A timed declaration or the `Clock` type, which S2 builds (FR-393)
    /// and no S3 check reads yet (FR-230): `unsupported_construct`/
    /// `not-yet-implemented`, never compiled unchecked.
    TimedNotChecked(super::refusal::TimedConstruct),
}

impl AssemblyCause {
    /// This cause's catalog code (FR-091 "Catalog codes").
    pub fn code(&self) -> Code {
        match self {
            Self::Profile(refusal) => refusal.code(),
            Self::EmptyUnitList => Code::InvalidPackage,
            Self::SourceObject(fault) => match fault {
                SourceObjectFault::UnsupportedType => Code::UnknownRequiredFeature,
                SourceObjectFault::MissingMember { .. }
                | SourceObjectFault::ModelAliasAsType { .. } => Code::MissingDeclaration,
                SourceObjectFault::SupertypeCycle { .. } => Code::InvalidPackage,
                SourceObjectFault::Normalization(refusal) => refusal.code,
                SourceObjectFault::Limit(_) => Code::StageLimitExceeded,
                SourceObjectFault::NotAnObjectType { .. }
                | SourceObjectFault::NotAReference { .. } => Code::InvalidModelBinding,
            },
            Self::UnresolvedTypeName { .. }
            | Self::UnresolvedUnitName { .. }
            | Self::UndeclaredAlias { .. }
            | Self::UnresolvedOperation { .. }
            | Self::UnresolvedTerminalModel { .. }
            | Self::UnresolvedTerminalState { .. }
            | Self::UnresolvedPopulationBound { .. } => Code::MissingDeclaration,
            Self::UnadmittedModel { .. } | Self::UnsuppliedImport { .. } => Code::MissingImport,
            Self::ModelType { .. } => Code::RuntimeInvariant,
            Self::AmbiguousTypeName { .. }
            | Self::DuplicateAlias { .. }
            | Self::DuplicateEnumMember { .. }
            | Self::DuplicateQuantityName { .. }
            | Self::AmbiguousOperation { .. }
            | Self::AmbiguousPopulationBound { .. }
            | Self::AmbiguousTerminal { .. }
            | Self::AmbiguousTerminalState { .. }
            | Self::AmbiguousPopulation { .. } => Code::AmbiguousDeclaration,
            Self::UnresolvedQuantityName { .. }
            | Self::UnresolvedDimensionTerm { .. }
            | Self::UnanchoredBaseDimension { .. } => Code::MissingDeclaration,
            Self::UnresolvedModelQuantityType { .. } => Code::MissingDeclaration,
            Self::DuplicateOperationBody { .. } | Self::DuplicateStateGraphClaim { .. } => {
                Code::ConflictingDeclaration
            }
            Self::QuantityCycle { .. } | Self::DimensionEquivalence { .. } => Code::InvalidPackage,
            Self::ZeroDenominator => Code::UndefinedExpression,
            Self::DecimalScaleLimit(_) => Code::StageLimitExceeded,
            Self::UnitGraphTopology { fault, .. } => match fault {
                TopologyFault::UnknownTarget => Code::MissingDeclaration,
                _ => Code::InvalidPackage,
            },
            Self::IllFormedBounds(_)
            | Self::ImportedTypeName { .. }
            | Self::OverNotObjectType { .. } => Code::IllTyped,
            Self::UnsupportedModelMember { .. } => Code::UnknownRequiredFeature,
            Self::AliasCycle { .. } => Code::InvalidPackage,
            Self::InvalidTypeDeclaration(invalid) => match &invalid.cause {
                DeclarationCause::DuplicateMember(_) => Code::AmbiguousDeclaration,
                DeclarationCause::Type(_)
                | DeclarationCause::Recursion { .. }
                | DeclarationCause::GeneralizationCycle { .. }
                | DeclarationCause::CompositeGeneralizationCycle { .. }
                | DeclarationCause::RedefinitionTarget(_)
                | DeclarationCause::RedefinitionConflict(_)
                | DeclarationCause::RedefinitionWidens(_) => Code::IllTyped,
                // Keys and object-type references come from the unit's own
                // handles and the admitted view's identities: one that does
                // not resolve is a broken invariant.
                DeclarationCause::DuplicateKey
                | DeclarationCause::UnknownDeclaration(_)
                | DeclarationCause::UnknownObjectType(_) => Code::RuntimeInvariant,
            },
            Self::TypeLimit(_) => Code::StageLimitExceeded,
            Self::Stopped(Stop::Cancelled { .. }) => Code::Cancelled,
            Self::Stopped(Stop::ValueLimit { .. }) => Code::StageLimitExceeded,
            Self::Stopped(Stop::Physical(_)) => Code::ResourceExhausted,
            Self::Stopped(Stop::Semantic(_)) => Code::RuntimeInvariant,
            Self::Handle(_) | Self::NominalAdmission(_) | Self::DimensionClassProjection(_) => {
                Code::RuntimeInvariant
            }
            Self::UnsupportedLayerForm { .. }
            | Self::UnselectedModelConstruct(_)
            | Self::TimedNotChecked(_) => Code::UnsupportedConstruct,
        }
    }

    /// The cause of a declared type handle that could not be encoded: a
    /// reached identity byte limit or a failed reservation as the stop it is,
    /// and anything else a broken invariant.
    pub(crate) fn handle(refusal: NodeKeyRefusal) -> Self {
        match refusal {
            NodeKeyRefusal::Identity(IdentityRefusal::InputBytes { bound, required }) => {
                Self::Stopped(Stop::ValueLimit {
                    limit: LimitKind::TextInputBytes,
                    bound,
                    needed: Needed::Exact(required),
                })
            }
            NodeKeyRefusal::Identity(IdentityRefusal::Allocation { requested }) => {
                Self::Stopped(Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: requested,
                }))
            }
            other => Self::Handle(other),
        }
    }

    /// The cause of a refused nominal admission: a kernel stop, or a broken
    /// invariant of `check`.
    pub(crate) fn nominal(refusal: NominalRefusal) -> Self {
        match refusal {
            NominalRefusal::Graph(invalid) => Self::NominalAdmission(invalid),
            NominalRefusal::Stopped(stop) => Self::Stopped(stop),
        }
    }

    /// The cause of a type-environment admission that produced no
    /// environment: a refusal, a structural ceiling or the kernel's stop.
    pub(crate) fn from_environment(error: EnvironmentError) -> Self {
        match error {
            EnvironmentError::Failure(EnvironmentFailure::Refused(invalid)) => {
                Self::InvalidTypeDeclaration(invalid)
            }
            EnvironmentError::Failure(EnvironmentFailure::Limit(limit)) => {
                Self::TypeLimit(stage_limit(limit))
            }
            EnvironmentError::Stopped(stop) => Self::Stopped(stop),
        }
    }

    /// This cause's catalog code and cause (FR-091 "Catalog codes",
    /// ADR-013 O-17).
    pub fn catalog_code(&self) -> CatalogCode {
        let cause = match self {
            Self::Profile(refusal) => refusal.cause(),
            Self::EmptyUnitList => "established-invariant-broken",
            Self::SourceObject(fault) => match fault {
                SourceObjectFault::UnsupportedType => "unsupported-feature",
                SourceObjectFault::MissingMember { .. }
                | SourceObjectFault::ModelAliasAsType { .. } => "missing-name",
                SourceObjectFault::SupertypeCycle { .. } => "definition-cycle",
                SourceObjectFault::Normalization(refusal) => refusal.cause.as_str(),
                SourceObjectFault::Limit(record) => {
                    fsl_foundation::stop_record::stage_limit_code(record).cause()
                }
                SourceObjectFault::NotAnObjectType { .. }
                | SourceObjectFault::NotAReference { .. } => "malformed-declaration",
            },
            Self::UnresolvedTypeName { .. }
            | Self::UnresolvedUnitName { .. }
            | Self::UnresolvedOperation { .. }
            | Self::UnresolvedTerminalModel { .. }
            | Self::UnresolvedTerminalState { .. }
            | Self::UnresolvedPopulationBound { .. } => "missing-name",
            Self::AmbiguousTypeName { .. }
            | Self::DuplicateAlias { .. }
            | Self::DuplicateEnumMember { .. }
            | Self::DuplicateQuantityName { .. }
            | Self::AmbiguousOperation { .. }
            | Self::AmbiguousPopulationBound { .. }
            | Self::AmbiguousTerminal { .. }
            | Self::AmbiguousTerminalState { .. }
            | Self::AmbiguousPopulation { .. } => "ambiguous-name",
            Self::UnresolvedQuantityName { .. }
            | Self::UnresolvedDimensionTerm { .. }
            | Self::UnanchoredBaseDimension { .. } => "missing-name",
            Self::UnresolvedModelQuantityType { .. } => "missing-name",
            Self::DuplicateOperationBody { .. } | Self::DuplicateStateGraphClaim { .. } => {
                "duplicate-declaration"
            }
            Self::QuantityCycle { .. } => "definition-cycle",
            Self::DimensionEquivalence { fault, .. } => match fault {
                EquivalenceFault::Conflicting => "conflicting-definition",
                EquivalenceFault::Incompatible => "incompatible-definition",
                EquivalenceFault::InvalidValue => "invalid-value",
            },
            Self::ZeroDenominator => "unproved-nonzero",
            Self::DecimalScaleLimit(limit) => limit.kind().catalog_cause(),
            // FSpec FR-142 rows 1, 5, 3 and 4.
            Self::UnitGraphTopology { fault, .. } => match fault {
                TopologyFault::UnknownTarget => "missing-name",
                TopologyFault::ZeroScale | TopologyFault::NonIdentityRoot => "invalid-value",
                TopologyFault::CrossDimensionTarget => "incompatible-definition",
                TopologyFault::TwoRoots => "conflicting-definition",
                TopologyFault::TargetCycle => "definition-cycle",
            },
            Self::IllFormedBounds(
                TypeFormFault::UnitArithmetic(_)
                | TypeFormFault::IneligibleMapKey
                | TypeFormFault::StepIdentityOutsideCapture,
            ) => "operator-ineligible",
            Self::IllFormedBounds(_) | Self::OverNotObjectType { .. } => "type-mismatch",
            Self::ImportedTypeName { .. } => "operator-ineligible",
            Self::UnsupportedModelMember { .. } => "unsupported-feature",
            Self::AliasCycle { .. } => "definition-cycle",
            Self::UndeclaredAlias { .. }
            | Self::UnadmittedModel { .. }
            | Self::UnsuppliedImport { .. } => "missing-selection",
            Self::ModelType { .. } => "established-invariant-broken",
            Self::InvalidTypeDeclaration(invalid) => match &invalid.cause {
                DeclarationCause::DuplicateMember(_) => "ambiguous-name",
                DeclarationCause::Type(cause) => cause.tag().unwrap_or("type-mismatch"),
                DeclarationCause::Recursion { .. }
                | DeclarationCause::GeneralizationCycle { .. }
                | DeclarationCause::CompositeGeneralizationCycle { .. }
                | DeclarationCause::RedefinitionTarget(_)
                | DeclarationCause::RedefinitionConflict(_)
                | DeclarationCause::RedefinitionWidens(_) => "type-mismatch",
                DeclarationCause::DuplicateKey
                | DeclarationCause::UnknownDeclaration(_)
                | DeclarationCause::UnknownObjectType(_) => "established-invariant-broken",
            },
            Self::TypeLimit(limit) => limit.kind().catalog_cause(),
            Self::Stopped(Stop::Physical(PhysicalStop::Allocation { .. })) => "allocation-failed",
            Self::Stopped(Stop::Physical(PhysicalStop::Capacity { .. })) => {
                "reservation-size-overflow"
            }
            Self::Stopped(Stop::ValueLimit { limit, .. }) => {
                super::refusal::value_limit_cause(*limit)
            }
            Self::Stopped(Stop::Physical(PhysicalStop::WorkspaceLimit { .. })) => {
                "insufficient-next-charge"
            }
            Self::Stopped(Stop::Cancelled { .. }) => "cancelled",
            Self::Stopped(Stop::Semantic(_)) => "established-invariant-broken",
            Self::Handle(_) | Self::NominalAdmission(_) | Self::DimensionClassProjection(_) => {
                "established-invariant-broken"
            }
            Self::UnsupportedLayerForm { form, .. } => form.refusal_cause(),
            Self::UnselectedModelConstruct(refusal) => refusal.family.refusal_cause(),
            Self::TimedNotChecked(_) => "not-yet-implemented",
        };
        CatalogCode::new(self.code().as_str(), cause)
    }

    /// Additional fields for non-stop causes and kernel storage refusals.
    pub fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        match self {
            Self::SourceObject(SourceObjectFault::Limit(_)) => None,
            Self::Stopped(Stop::Physical(PhysicalStop::Allocation { requested_bytes })) => Some(
                BTreeMap::from([("requested", format!("bytes:{requested_bytes}"))]),
            ),
            Self::Stopped(Stop::Physical(PhysicalStop::Capacity { requested })) => {
                Some(BTreeMap::from([("upstream", format!("{requested:?}"))]))
            }
            _ => None,
        }
    }
}

/// One assembler error: its cause and the span it concerns, a
/// `Locus::Region` over the unit (ADR-013 T-5): the assembler runs before
/// check mints any occurrence key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AssemblyError {
    /// The typed cause.
    pub cause: AssemblyCause,
    /// The span of the type form, `using` field, selection or declared
    /// name it concerns.
    pub span: Span,
}

/// A declared record's, tuple's or union's members, as written.
enum Members {
    Record(Vec<RecordFieldForm>),
    Tuple(Vec<TypeForm>),
    Union(Vec<fsl_forms::UnionMemberForm>),
}

/// A declared record, tuple or union.
struct Composite {
    name: DeclaredName,
    members: Members,
}

/// Which declaration a declared type name binds.
#[derive(Clone, Copy)]
enum Declared {
    Alias(usize),
    Composite,
    Enum(usize),
}

mod clock_forms;

pub use clock_forms::{ClockReadingDeclaration, ClockSite, ClockSlot, ClockTypePosition, ClockUse};

/// A timed declaration with the complete S2 form and source span that S3
/// needs to check it (FR-230).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TimedDeclaration {
    /// `time Model dense/tick ...`.
    TimeSource {
        /// The S2 form.
        form: TimeSourceForm,
        /// The key of its source unit among the package's source owners
        /// (`time_source_owner`), which reads its model alias (FR-480
        /// "Selections and imports").
        owner: String,
    },
    /// `time invariant ...`.
    TimeInvariant(TimeInvariantForm),
    /// `urgent ...`.
    Urgent(UrgentForm),
    /// A `Clock` the unit's own source writes in a type position.
    ClockType(ClockTypePosition),
}

impl TimedDeclaration {
    pub(super) const fn construct(&self) -> TimedConstruct {
        match self {
            Self::TimeSource { .. } => TimedConstruct::TimeSource,
            Self::TimeInvariant(_) => TimedConstruct::TimeInvariant,
            Self::Urgent(_) => TimedConstruct::Urgent,
            Self::ClockType(_) => TimedConstruct::Clock,
        }
    }

    pub(super) const fn span(&self) -> Span {
        match self {
            Self::TimeSource { form, .. } => form.span,
            Self::TimeInvariant(form) => form.span,
            Self::Urgent(form) => form.span,
            Self::ClockType(position) => position.span,
        }
    }

    /// The declaration FR-230's facet gate names as the construct's owner:
    /// the model for a `time` member, `time invariant` or `urgent`
    /// declaration, and the declaration whose type form writes a `Clock`.
    /// A `time invariant` or `urgent` declaration names no model: its owner
    /// is `model`, the unit's timed model, and its own name only when the
    /// unit has no one model it can belong to.
    pub(super) fn owner<'a>(&'a self, model: Option<&'a str>) -> &'a str {
        match self {
            Self::TimeSource { form, .. } => &form.model.name,
            Self::TimeInvariant(invariant) => model.unwrap_or(&invariant.name.name),
            Self::Urgent(urgent) => model.unwrap_or(&urgent.name.name),
            Self::ClockType(position) => &position.owner,
        }
    }

    /// The key the package's source owners record its unit under: a
    /// `time` member's [`time_source_owner`] key, a `time invariant`'s or
    /// `urgent` declaration's own name, and the name of the declaration
    /// whose type form writes a `Clock`.
    pub(super) fn source_owner(&self) -> &str {
        match self {
            Self::TimeSource { owner, .. } => owner,
            Self::TimeInvariant(invariant) => &invariant.name.name,
            Self::Urgent(urgent) => &urgent.name.name,
            Self::ClockType(position) => &position.owner,
        }
    }
}

/// The source-owner key of the package's `index`th time source, in source
/// unit order: a time source declares no name of its own.
pub(super) fn time_source_owner(index: usize) -> String {
    format!("time_source:{index}")
}

/// The source-owner key of the package's `index`th task-set declaration
/// (`taskset`, `schedulable`, `response`, `release` or `mode switch`), in
/// source unit order.
pub(super) fn task_set_owner(index: usize) -> String {
    format!("task_set {index}")
}

/// The unit's declarations, split by kind, and the names they bind.
struct Unit {
    /// The source span of each selected model alias, used for generated roots.
    model_selection_spans: BTreeMap<String, Span>,
    /// Original source type forms, including clock components omitted from data.
    source_types: Vec<DeclarationForm>,
    aliases: Vec<AliasForm>,
    dimensions: Vec<DimensionForm>,
    equivalences: Vec<DimensionEquivalenceForm>,
    units: Vec<UnitForm>,
    composites: Vec<Composite>,
    enums: Vec<EnumForm>,
    functions: Vec<FunctionDeclaration>,
    /// Each declared type name's declarations, with the span of each name.
    declared: BTreeMap<String, Vec<(Declared, Span)>>,
    /// Each source `object` declaration, in source order (FR-569).
    objects: Vec<fsl_forms::ObjectForm>,
    object_sources: Vec<Option<RawSourceRef>>,
    /// State clause declarations in declaration order (FR-102), resolved
    /// by the caller into `StateClauseDeclaration`s (FR-104).
    state_clauses: Vec<StateClauseForm>,
    /// Operation body declarations in declaration order (FR-102), resolved
    /// by the caller into `OperationBodyDeclaration`s (FR-104).
    operation_bodies: Vec<OperationBodyForm>,
    operation_body_sources: Vec<Option<RawSourceRef>>,
    /// `bound` declarations in declaration order (FR-380), resolved by the
    /// caller into the admitted models' authored population bounds.
    population_bounds: Vec<PopulationBoundForm>,
    /// Each `protocol` declaration's form, in source order, for FR-113's
    /// `check::protocol_clause` checker to resolve at S3.
    protocols: Vec<fsl_forms::ProtocolDeclarationForm>,
    /// Each `temporal` clause's form, in source order, for FR-326's
    /// `check::temporal_clause` checker to resolve at S3.
    temporal_clauses: Vec<super::temporal_clause::TemporalDeclaration>,
    /// Each `abstraction` declaration (FR-304), in source order, for
    /// `SourceCheckedGraph::abstraction` to check at S3.
    abstractions: Vec<fsl_forms::AbstractionDeclarationForm>,
    /// Each `guarantee` declaration (FSpec FR-490), in source order.
    guarantees: Vec<fsl_forms::GuaranteeDeclarationForm>,
    /// Each `induction` declaration (FR-1064), in source order.
    inductions: Vec<fsl_forms::InductionDeclarationForm>,
    /// Each `compose` declaration (FSpec FR-491), in source order.
    compositions: Vec<fsl_forms::CompositionDeclarationForm>,
    /// Each `hyper` clause and `relation`, in source order, for
    /// `check::hyper_clause` to resolve at S3.
    hyper_clauses: Vec<super::hyper_clause::HyperDeclaration>,
    probabilistic: Vec<super::ProbabilisticDeclaration>,
    /// Each `terminal` declaration's form, in source order, resolved by the
    /// caller into the model's `TerminalClauseDeclaration`s (FR-124).
    terminals: Vec<TerminalDeclarationForm>,
    /// Each `refinement` declaration's form, in source order, resolved by the
    /// caller into the unit's `RefinementDeclaration`s (FR-135).
    refinements: Vec<fsl_forms::RefinementForm>,
    /// Each `hybrid` declaration's form, in source order, resolved by the
    /// caller into the unit's `HybridDeclaration`s (FR-447).
    hybrids: Vec<fsl_forms::HybridForm>,
    /// Each selected extension's declaration form, in source order, for
    /// `check::extension` to check against its typed-node schema (FR-354).
    extensions: Vec<fsl_forms::ExtensionForm>,
    /// The timed declarations in source order, with their complete S2 forms.
    timed: Vec<TimedDeclaration>,
    /// The unit's clock-reading declarations in source order (FR-230
    /// "Clock-reading declarations"), held out of the value world.
    clock_reading: Vec<ClockReadingDeclaration>,
    /// The task sets and the claims over them in source order (FSL FR-246).
    task_sets: Vec<super::task_set::TaskSetDeclaration>,
    /// Each state-graph claim's form, in source order, resolved by the
    /// caller into `StateGraphDeclaration`s (FR-165).
    state_graph_claims: Vec<fsl_forms::StateGraphClaimForm>,
    /// Verification plan source forms, kept outside the checked clause graph
    /// and checked at S3 (FR-753).
    verification_plans: Vec<fsl_forms::VerificationPlanForm>,
    /// Each bounded synthesis declaration, in source order (FR-754).
    syntheses: Vec<fsl_forms::SynthesisForm>,
}

impl Unit {
    #[implements("FR-096-AC-1", "FR-302-AC-7")]
    fn new(
        forms: Vec<fsl_forms::ParsedForm>,
        form_sources: &[RawSourceRef],
        package_bearing: BTreeSet<String>,
        model_selection_spans: BTreeMap<String, Span>,
    ) -> Self {
        let mut clock_forms = clock_forms::classify(&forms, package_bearing);
        let mut unit = Self {
            model_selection_spans,
            source_types: forms
                .iter()
                .filter_map(|form| match form.form() {
                    declaration @ DeclarationForm::Record(record)
                        if clock_forms.bearing_types.contains(&record.name.name) =>
                    {
                        Some(declaration.clone())
                    }
                    declaration @ DeclarationForm::Tuple(tuple)
                        if clock_forms.bearing_types.contains(&tuple.name.name) =>
                    {
                        Some(declaration.clone())
                    }
                    declaration @ DeclarationForm::Union(union)
                        if clock_forms.bearing_types.contains(&union.name.name) =>
                    {
                        Some(declaration.clone())
                    }
                    declaration @ DeclarationForm::Alias(alias)
                        if clock_forms.bearing_types.contains(&alias.name.name) =>
                    {
                        Some(declaration.clone())
                    }
                    _ => None,
                })
                .collect(),
            aliases: Vec::new(),
            dimensions: Vec::new(),
            equivalences: Vec::new(),
            units: Vec::new(),
            composites: Vec::new(),
            enums: Vec::new(),
            functions: Vec::new(),
            declared: BTreeMap::new(),
            objects: Vec::new(),
            object_sources: Vec::new(),
            state_clauses: Vec::new(),
            operation_bodies: Vec::new(),
            operation_body_sources: Vec::new(),
            population_bounds: Vec::new(),
            protocols: Vec::new(),
            temporal_clauses: Vec::new(),
            abstractions: Vec::new(),
            guarantees: Vec::new(),
            inductions: Vec::new(),
            compositions: Vec::new(),
            hyper_clauses: Vec::new(),
            probabilistic: Vec::new(),
            terminals: Vec::new(),
            refinements: Vec::new(),
            hybrids: Vec::new(),
            extensions: Vec::new(),
            timed: Vec::new(),
            clock_reading: Vec::new(),
            task_sets: Vec::new(),
            state_graph_claims: Vec::new(),
            verification_plans: Vec::new(),
            syntheses: Vec::new(),
        };
        unit.timed.extend(
            std::mem::take(&mut clock_forms.positions)
                .into_iter()
                .map(TimedDeclaration::ClockType),
        );
        // Each time source's position among the unit's time sources, the key
        // of its source unit (`time_source_owner`).
        let mut time_sources = 0usize;
        for (index, form) in forms.into_iter().enumerate() {
            let span = form.span();
            let time_source = time_sources;
            if matches!(form.form(), DeclarationForm::TimeSource(_)) {
                time_sources += 1;
            }
            let form = match clock_forms.dispositions.remove(&index) {
                None => form.into_form(),
                Some(clock_forms::Disposition::Drop) => continue,
                Some(clock_forms::Disposition::Reading) => {
                    if let DeclarationForm::Function(function) = form.into_form() {
                        unit.clock_reading
                            .push(clock_forms::reading(&clock_forms, *function));
                    }
                    continue;
                }
                Some(clock_forms::Disposition::DataPart) => {
                    clock_forms::data_part(&clock_forms, form.into_form())
                }
            };
            match form {
                DeclarationForm::Function(function) => unit.functions.push(*function),
                DeclarationForm::Object(object) => {
                    unit.objects.push(*object);
                    unit.object_sources.push(form_sources.get(index).cloned());
                }
                DeclarationForm::Abstraction(abstraction) => unit.abstractions.push(*abstraction),
                DeclarationForm::Guarantee(guarantee) => unit.guarantees.push(*guarantee),
                DeclarationForm::Induction(induction) => unit.inductions.push(*induction),
                DeclarationForm::Composition(composition) => {
                    unit.compositions.push(*composition);
                }
                DeclarationForm::Alias(alias) => {
                    unit.declare(&alias.name, Declared::Alias(unit.aliases.len()));
                    unit.aliases.push(alias);
                }
                DeclarationForm::Record(record) => {
                    unit.declare(&record.name, Declared::Composite);
                    unit.composites.push(Composite {
                        name: record.name,
                        members: Members::Record(record.fields),
                    });
                }
                DeclarationForm::Tuple(tuple) => {
                    unit.declare(&tuple.name, Declared::Composite);
                    unit.composites.push(Composite {
                        name: tuple.name,
                        members: Members::Tuple(tuple.elements),
                    });
                }
                DeclarationForm::Dimension(dimension) => unit.dimensions.push(dimension),
                DeclarationForm::DimensionEquivalence(equivalence) => {
                    unit.equivalences.push(*equivalence)
                }
                DeclarationForm::Unit(quantity) => unit.units.push(*quantity),
                DeclarationForm::Enum(enumeration) => {
                    unit.declare(&enumeration.name, Declared::Enum(unit.enums.len()));
                    unit.enums.push(enumeration);
                }
                DeclarationForm::StateClause(clause) => unit.state_clauses.push(*clause),
                DeclarationForm::OperationBody(body) => {
                    unit.operation_bodies.push(*body);
                    unit.operation_body_sources
                        .push(form_sources.get(index).cloned());
                }
                DeclarationForm::PopulationBound(bound) => unit.population_bounds.push(bound),
                DeclarationForm::Protocol(protocol) => unit.protocols.push(*protocol),
                DeclarationForm::Union(union) => {
                    unit.declare(&union.name, Declared::Composite);
                    unit.composites.push(Composite {
                        name: union.name,
                        members: Members::Union(union.members),
                    });
                }
                DeclarationForm::Terminal(terminal) => unit.terminals.push(*terminal),
                DeclarationForm::Refinement(refinement) => unit.refinements.push(*refinement),
                DeclarationForm::Hybrid(hybrid) => unit.hybrids.push(*hybrid),
                DeclarationForm::Extension(extension) => unit.extensions.push(*extension),
                DeclarationForm::TimeSource(time) => {
                    unit.timed.push(TimedDeclaration::TimeSource {
                        form: *time,
                        owner: time_source_owner(time_source),
                    })
                }
                DeclarationForm::TimeInvariant(invariant) => {
                    unit.timed.push(TimedDeclaration::TimeInvariant(*invariant))
                }
                DeclarationForm::Urgent(urgent) => {
                    unit.timed.push(TimedDeclaration::Urgent(*urgent))
                }
                DeclarationForm::Taskset(set) => unit
                    .task_sets
                    .push(super::task_set::TaskSetDeclaration::Taskset(set)),
                DeclarationForm::Schedulable(claim) => unit
                    .task_sets
                    .push(super::task_set::TaskSetDeclaration::Schedulable(claim)),
                DeclarationForm::Response(claim) => unit
                    .task_sets
                    .push(super::task_set::TaskSetDeclaration::Response(claim)),
                DeclarationForm::Release(release) => unit
                    .task_sets
                    .push(super::task_set::TaskSetDeclaration::Release(release)),
                DeclarationForm::ModeSwitch(switch) => unit
                    .task_sets
                    .push(super::task_set::TaskSetDeclaration::ModeSwitch(switch)),
                DeclarationForm::HyperBehaviours(clause) => unit
                    .hyper_clauses
                    .push(super::hyper_clause::HyperDeclaration::Behaviours(*clause)),
                DeclarationForm::HyperFinite(clause) => unit
                    .hyper_clauses
                    .push(super::hyper_clause::HyperDeclaration::Finite(*clause)),
                DeclarationForm::ModelRelation(clause) => unit
                    .hyper_clauses
                    .push(super::hyper_clause::HyperDeclaration::Relation(*clause)),
                DeclarationForm::Random(random) => unit
                    .probabilistic
                    .push(super::ProbabilisticDeclaration::Random(random)),
                DeclarationForm::Reward(reward) => unit
                    .probabilistic
                    .push(super::ProbabilisticDeclaration::Reward(reward)),
                DeclarationForm::Delay(delay) => unit
                    .probabilistic
                    .push(super::ProbabilisticDeclaration::Delay(delay)),
                DeclarationForm::Workload(workload) => unit
                    .probabilistic
                    .push(super::ProbabilisticDeclaration::Workload(workload)),
                DeclarationForm::Probabilistic(claim) => unit
                    .probabilistic
                    .push(super::ProbabilisticDeclaration::Claim(claim)),
                DeclarationForm::StateGraphClaim(claim) => unit.state_graph_claims.push(*claim),
                DeclarationForm::VerificationPlan(plan) => {
                    unit.verification_plans.push(*plan);
                }
                DeclarationForm::Temporal(clause) => {
                    unit.temporal_clauses
                        .push(super::temporal_clause::TemporalDeclaration {
                            form: *clause,
                            span,
                        });
                }
                DeclarationForm::Synthesis(synthesis) => unit.syntheses.push(*synthesis),
            }
        }
        // The `Clock` type positions were listed first; FR-230's gate reads
        // every timed construct in source order.
        unit.timed.sort_by_key(|form| form.span().start);
        unit
    }

    fn declare(&mut self, name: &DeclaredName, declared: Declared) {
        self.declared
            .entry(name.name.clone())
            .or_default()
            .push((declared, name.span));
    }

    /// The spans of every declaration `name` binds.
    fn candidates(&self, name: &str) -> Vec<Span> {
        self.declared
            .get(name)
            .map(|declared| declared.iter().map(|(_, span)| *span).collect())
            .unwrap_or_default()
    }
}

/// The names the assembler resolves type forms against while it builds the
/// package: each declared record's and tuple's `ValueType::Composite`, each
/// enum and each alias once resolved (the order `check`'s scope binds them
/// in). A package-owned type `M::T` resolves through the writing unit's
/// model alias instead ([`ModelSpellings`]).
#[derive(Default)]
struct Names {
    unit_table: std::cell::RefCell<filament_semantic_value::quantity::UnitTable>,
    types: BTreeMap<String, Vec<ValueType>>,
    authoring_enum_rows: Vec<NodeKey>,
    /// The unit's declared units by name, for `Quantity<u>`.
    units: BTreeMap<String, filament_exact::UnitId>,
    /// Duplicate source unit names and the span of each candidate declaration.
    ambiguous_units: BTreeMap<String, Vec<Span>>,
}

impl Names {
    /// These names as the unit `unit` reads them (the primary unit when
    /// `None`), its model aliases spelled through `spellings`.
    fn in_unit<'a>(
        &'a self,
        spellings: &'a ModelSpellings,
        unit: Option<&'a RawSourceRef>,
        exact: Exact<'a>,
    ) -> UnitNames<'a> {
        UnitNames {
            names: self,
            exact,
            spellings,
            unit,
            authoring: None,
        }
    }
}

/// The package's names as one source unit reads them.
struct UnitNames<'a> {
    names: &'a Names,
    spellings: &'a ModelSpellings,
    unit: Option<&'a RawSourceRef>,
    authoring: Option<(&'a super::AuthoringObservation, &'a Unit)>,
    exact: Exact<'a>,
}

impl<'a> UnitNames<'a> {
    fn with_authoring(
        mut self,
        query: Option<&'a super::AuthoringObservation>,
        unit: &'a Unit,
    ) -> Self {
        self.authoring = query.map(|query| (query, unit));
        self
    }

    fn authoring_type_target(
        &self,
        unit: &Unit,
        name: &str,
        value_type: &ValueType,
    ) -> Option<super::authoring::Target> {
        use super::authoring::Target;
        match unit.declared.get(name)?.as_slice() {
            [(Declared::Alias(index), _)] => Some(Target::SourceAlias(*index)),
            [(Declared::Composite, _)] => match value_type {
                ValueType::Composite(node) => Some(Target::Declaration(node.clone())),
                _ => None,
            },
            [(Declared::Enum(index), _)] => self
                .names
                .authoring_enum_rows
                .get(*index)
                .cloned()
                .map(Target::Declaration),
            _ => None,
        }
    }
    fn settle_type_site(&self) {
        let Some((query, unit)) = self.authoring else {
            return;
        };
        if query.kind() != super::AuthoringQueryKind::Completion {
            return;
        }
        query.with_state(|state| {
            let Some(span) = state.type_site.take() else { return };
            if !state.charge(1, std::mem::size_of::<super::authoring::ScopeObservation>()) {
                return;
            }
            let mut candidates = Vec::new();
            for spelling in self.names.types.keys() {
                if !state.charge(1, 0) {
                    return;
                }
                let [value_type] = self.named_types(spelling) else {
                    continue;
                };
                if super::type_form::is_native_scalar_name(spelling) {
                    continue;
                }
                let Some(target) = self.authoring_type_target(unit, spelling, value_type) else {
                    continue;
                };
                if !state.charge(
                    0,
                    std::mem::size_of::<super::authoring::CandidateObservation>() + spelling.len(),
                ) {
                    return;
                }
                let admitted_type = if matches!(&target,
                    super::authoring::Target::SourceAlias(index) if !state.alias_types.contains_key(index)
                ) {
                    let Some(value_type) = state.retained_copy(value_type) else { return; };
                    Some(super::ResolvedDeclarationType::AdmittedValue(value_type))
                } else {
                    None
                };
                candidates.push(super::authoring::CandidateObservation {
                    spelling: spelling.clone(),
                    target,
                    admitted_type,
                });
            }
            state.scope = Some(super::authoring::ScopeObservation {
                region: span,
                replacement: span,
                candidates,
            });
            state.independent_profile();
        });
    }
}

impl TypeNames for UnitNames<'_> {
    fn exact(&self) -> Exact<'_> {
        self.exact
    }

    fn named_types(&self, name: &str) -> &[ValueType] {
        self.spellings.types(self.unit, name, &self.names.types)
    }

    fn observe_type(&self, name: &fsl_forms::NameForm, value_type: &ValueType) {
        let Some((query, unit)) = self.authoring else {
            return;
        };
        if let Some(target) = self.authoring_type_target(unit, &name.name, value_type) {
            query.independent_context(name.span);
            query.record_use(name.span, || target);
        }
    }

    fn observe_type_site(&self, span: Span) {
        let Some((query, _)) = self.authoring else {
            return;
        };
        if query.kind() != super::AuthoringQueryKind::Completion || !query.contains(span) {
            return;
        }
        query.with_state(|state| {
            if state
                .type_site
                .is_none_or(|known| span.end - span.start < known.end - known.start)
                && state.charge(1, 0)
            {
                state.type_site = Some(span);
            }
        });
    }

    fn observe_object_type(&self, name: &fsl_forms::NameForm, object: Option<&EffectiveId>) {
        let Some((query, _)) = self.authoring else {
            return;
        };
        query.reference_type(name, object, self.spellings, self.unit);
    }

    fn observe_missing_type(&self, name: &fsl_forms::NameForm) {
        if let Some((query, _)) = self.authoring {
            query.unbound(name.span);
        }
    }

    fn unbounded_rational(&self, name: &str) -> bool {
        self.spellings.unbounded_rational(self.unit, name)
    }

    fn object_type_named(&self, name: &str) -> Option<EffectiveId> {
        self.spellings.object_type(self.unit, name)
    }

    fn with_unit<T>(
        &self,
        id: filament_exact::UnitId,
        read: impl FnOnce(&filament_semantic_value::quantity::QuantityUnit) -> T,
    ) -> Option<T> {
        self.names.unit_table.borrow().get(id).map(read)
    }

    fn with_quantity<T>(
        &self,
        quantity: &filament_exact::Quantity,
        read: impl FnOnce(filament_semantic_value::quantity::UnitQuantity<'_>) -> T,
    ) -> Option<T> {
        self.names.unit_table.borrow().resolve(quantity).map(read)
    }

    fn with_nominal_node<T>(
        &self,
        key: &NodeKey,
        read: impl FnOnce(&filament_semantic_value::unit::NominalUnitNode) -> T,
    ) -> Option<T> {
        self.names.unit_table.borrow().nominal_node(key).map(read)
    }

    /// Form `unit` against the units already held, recording it when it is
    /// new.
    fn retain_unit(
        &self,
        unit: filament_semantic_value::quantity::IdentifiedUnit,
    ) -> Result<filament_exact::UnitId, Stop> {
        let (id, formed) = {
            let table = self.names.unit_table.borrow();
            let mut scope = filament_semantic_value::quantity::UnitScope::new(&table);
            let id = scope.form(unit, self.exact.bounds(), self.exact.storage())?;
            (id, scope.into_formed())
        };
        self.names.unit_table.borrow_mut().append(formed);
        Ok(id)
    }

    fn unit_named(&self, name: &str) -> Option<filament_exact::UnitId> {
        match self.spellings.spelled(self.unit, name) {
            Spelled::Model(_) => self.spellings.unit(self.unit, name),
            Spelled::Other => self.names.units.get(name).cloned(),
        }
    }

    #[implements("FR-091-AC-44", "FR-505-AC-12")]
    fn ambiguous_unit_name(&self, name: &str) -> Option<&[Span]> {
        if let Some(spans) = self.names.ambiguous_units.get(name) {
            return Some(spans);
        }
        None
    }

    fn unit_packages(&self, name: &str) -> Vec<String> {
        self.spellings.declaring_packages(self.unit, name)
    }
}

/// What a selected model declares in the type environment: its object types,
/// its record value types and event types as composites, and where those keep
/// the fields their ancestors name.
struct ModelTypes {
    objects: Vec<ObjectTypeDeclaration>,
    composites: Vec<CompositeDeclaration>,
    variant_types: Vec<VariantTypeDeclaration>,
    /// Each model alias type's `alias::T` name and its declaration (FSpec
    /// FR-322 "Named type arguments"); a model scalar names no alias.
    model_aliases: Vec<(String, crate::value::member::TypeArgumentAlias)>,
    /// Each scalar or alias type's `alias::T` name and its admitted kernel type.
    scalars: Vec<(String, ValueType)>,
    model_records: ModelRecords,
    relationships: Vec<RelationshipDeclaration>,
    /// The members declared with no checked type (FR-056-AC-43).
    untyped_members: Vec<UntypedMember>,
    /// Each record value type's and event type's composite declaration node.
    handles: BTreeMap<DeclarationKey, NodeKey>,
}

impl ModelTypes {
    /// Every type name these declarations bind, each `first::T`, by member
    /// `T`: composites, object types, variant types, scalar types and aliases,
    /// in the order the package's names bind them.
    fn package_names(&self, first: &str, exact: Exact<'_>) -> Result<PackageNames, Stop> {
        let composites = self.composites.iter().map(|declaration| {
            (
                declaration.name(),
                ModelName {
                    types: vec![ValueType::Composite(declaration.key())],
                    ..ModelName::default()
                },
            )
        });
        let objects = self.objects.iter().map(|declaration| {
            (
                declaration.name(),
                ModelName {
                    types: vec![ValueType::Reference(declaration.key())],
                    object: Some(declaration.key()),
                    variant: None,
                },
            )
        });
        let variant_types = self.variant_types.iter().map(|declared| {
            (
                declared.name(),
                ModelName {
                    types: vec![ValueType::Enum(declared.shape())],
                    object: None,
                    variant: Some(declared.key()),
                },
            )
        });
        let scalars = self
            .scalars
            .iter()
            .map(|(name, value_type)| {
                Ok((
                    name.as_str(),
                    ModelName {
                        types: vec![value_type.checked_copy(exact.bounds(), exact.storage())?],
                        ..ModelName::default()
                    },
                ))
            })
            .collect::<Result<Vec<_>, Stop>>()?;
        Ok(package_names(
            first,
            composites
                .chain(objects)
                .chain(variant_types)
                .chain(scalars),
        ))
    }
}

/// The names the unit's `object` declarations share with its other
/// declarations (FR-569 "Name resolution and collisions"): an object type or
/// population whose name equals another declaration's, a model alias, a
/// profile alias or an import alias is refused at every declaration of the
/// name.
fn source_name_collisions(
    unit: &Unit,
    selections: &fsl_foundation::selection::SourceSelections,
    errors: &mut Vec<AssemblyError>,
) {
    let mut owners: BTreeMap<&str, Vec<Span>> = BTreeMap::new();
    let mut source: BTreeSet<&str> = BTreeSet::new();
    for object in &unit.objects {
        owners
            .entry(object.name.name.as_str())
            .or_default()
            .push(object.name.span);
        source.insert(object.name.name.as_str());
        for member in &object.members {
            if let fsl_forms::ObjectMemberForm::Population(population) = member {
                owners
                    .entry(population.name.name.as_str())
                    .or_default()
                    .push(population.name.span);
                source.insert(population.name.name.as_str());
            }
        }
    }
    for (name, declarations) in &unit.declared {
        if let Some(spans) = owners.get_mut(name.as_str()) {
            spans.extend(declarations.iter().map(|(_, span)| *span));
        }
    }
    for function in &unit.functions {
        if let Some(spans) = owners.get_mut(function.name.as_str()) {
            // A function not read from a source unit has no span: the empty
            // span stands for it.
            spans.push(
                function
                    .spans()
                    .map_or(Span { start: 0, end: 0 }, |s| s.declaration),
            );
        }
    }
    for clause in &unit.state_clauses {
        if let Some(spans) = owners.get_mut(clause.name.name.as_str()) {
            spans.push(clause.name.span);
        }
    }
    let aliases = selections
        .models
        .iter()
        .map(|selection| (selection.alias.as_str(), selection.span))
        .chain(
            selections
                .profiles
                .iter()
                .map(|selection| (selection.selection.alias.as_str(), selection.span)),
        )
        .chain(
            selections
                .imports
                .iter()
                .filter_map(|selection| Some((selection.alias.as_deref()?, selection.span))),
        );
    for (alias, span) in aliases {
        if let Some(spans) = owners.get_mut(alias) {
            spans.push(span);
        }
    }
    for (name, mut spans) in owners {
        if spans.len() < 2 || !source.contains(name) {
            continue;
        }
        spans.sort_by_key(|span| span.start);
        for span in &spans {
            errors.push(AssemblyError {
                cause: AssemblyCause::AmbiguousTypeName {
                    name: name.to_owned(),
                    candidates: spans.clone(),
                    native: false,
                },
                span: *span,
            });
        }
    }
}

/// The first `count` model selections that `unit` itself makes: the ones it
/// declares and the ones it repeats from an earlier unit. `units` gives each
/// selection's declaring unit and `repeated` each repeat's kept selection and
/// repeating unit.
fn unit_model_selections<'a>(
    selections: &'a [fsl_foundation::selection::ModelSelection],
    count: usize,
    units: &[usize],
    repeated: &[(usize, usize)],
    unit: usize,
) -> Vec<&'a fsl_foundation::selection::ModelSelection> {
    let declared = units
        .iter()
        .take(count)
        .enumerate()
        .filter(|(_, declaring)| **declaring == unit)
        .map(|(index, _)| index);
    let repeats = repeated
        .iter()
        .filter(|(kept, repeating)| *repeating == unit && *kept < count)
        .map(|(kept, _)| *kept);
    let mut indices: Vec<usize> = declared.chain(repeats).collect();
    indices.sort_unstable();
    indices.dedup();
    indices
        .into_iter()
        .filter_map(|index| selections.get(index))
        .collect()
}

/// One unit's `object` declarations as the model selected under the empty
/// alias (FR-569 "The source model"), with the selection that names it.
/// `identity` is the model's package identity.
fn source_model(
    objects: &[fsl_forms::ObjectForm],
    declared_types: &BTreeSet<String>,
    foreign: &[(&str, &DomainPackage)],
    identity: String,
    meter: &mut crate::model::accounting::NormalizationSteps,
    exact: Exact<'_>,
    errors: &mut Vec<AssemblyError>,
) -> Option<(
    fsl_foundation::selection::ModelSelection,
    SelectedModel,
    BTreeMap<DeclarationKey, Vec<String>>,
)> {
    let first = objects.first()?;
    let (package, identity_fields) = match super::source_model::build(
        objects,
        &super::source_model::Context {
            identity: &identity,
            declared_types,
            foreign,
            exact,
        },
    ) {
        Ok(built) => built,
        Err(found) => {
            errors.extend(found);
            return None;
        }
    };
    let view = match crate::model::normalize::normalize_on(
        &package,
        meter,
        exact.bounds(),
        exact.storage(),
    ) {
        crate::model::normalize::NormalizeOutcome::Completed(view) => view,
        crate::model::normalize::NormalizeOutcome::Refused(refusals) => {
            errors.push(AssemblyError {
                cause: AssemblyCause::SourceObject(SourceObjectFault::Normalization(Box::new(
                    refusals.into_first(),
                ))),
                span: first.name.span,
            });
            return None;
        }
        crate::model::normalize::NormalizeOutcome::Incomplete(incomplete) => {
            errors.push(AssemblyError {
                cause: AssemblyCause::SourceObject(SourceObjectFault::Limit(incomplete)),
                span: first.name.span,
            });
            return None;
        }
        crate::model::normalize::NormalizeOutcome::Stopped(stop) => {
            errors.push(AssemblyError {
                cause: AssemblyCause::Stopped(stop),
                span: first.name.span,
            });
            return None;
        }
    };
    let selection = fsl_foundation::selection::ModelSelection {
        alias: super::source_model::ALIAS.to_owned(),
        identity,
        span: first.span,
        identity_span: first.name.span,
    };
    Some((
        selection.clone(),
        SelectedModel {
            alias: selection.alias,
            span: selection.span,
            view,
            operation_clauses: Vec::new(),
            type_invariants: Vec::new(),
        },
        identity_fields,
    ))
}

/// The object types of the domain package admitted for the `model`
/// declaration `alias`, each named `alias::T` with `T` its artifact id, and
/// declaring its supertypes by their effective identities and its fields
/// with their value types, presences and redefinitions, and its operations
/// (FR-103). Record and event value types are emitted as composites with
/// their effective fields. Systems parts, ports, allocations, relationships
/// and populations name no value-type entry; they stay in the admitted model
/// view used for model-reference binding. Each
/// object type's operations go into `table`, keyed by its effective
/// identity, beside the type environment rather than in it.
fn model_object_types(
    alias: &str,
    model: &SelectedModel,
    span: Span,
    table: &mut OperationTable,
    units: &BTreeMap<String, filament_exact::UnitId>,
    foreign: &[&SelectedModel],
    exact: Exact<'_>,
) -> Result<ModelTypes, Vec<AssemblyError>> {
    let package = model.view.domain_package();
    let identities = model.view.type_identities();
    let error = |cause| AssemblyError { cause, span };
    let stopped = |stop| vec![error(AssemblyCause::Stopped(stop))];
    let broken = |node: &str| {
        error(AssemblyCause::ModelType {
            alias: alias.to_owned(),
            node: node.to_owned(),
        })
    };
    let unsupported = |node: &str| {
        error(AssemblyCause::UnsupportedModelMember {
            alias: alias.to_owned(),
            node: node.to_owned(),
        })
    };
    let mut records: BTreeMap<&DeclarationKey, &DomainPackageRecord> = package
        .records
        .iter()
        .map(|record| (record.key(), record))
        .collect();
    let mut errors = Vec::new();
    let mut variant_types = Vec::new();
    let mut variant_shapes = BTreeMap::<&DeclarationKey, EnumShape>::new();
    match variant_type_declarations(&model.view, alias, exact.bounds(), exact.storage()) {
        Ok(declared) => {
            for (key, declaration) in declared {
                if let Some((owned, _)) = records.get_key_value(&key) {
                    variant_shapes.insert(owned, declaration.shape());
                }
                variant_types.push(declaration);
            }
        }
        Err(VariantTypeFault::Broken(node)) => errors.push(broken(&node)),
        Err(VariantTypeFault::Stopped(stop)) => return Err(stopped(stop)),
    }
    let mut fields: BTreeMap<&DeclarationKey, Vec<FieldDeclaration>> = BTreeMap::new();
    let mut operations: BTreeMap<&DeclarationKey, Vec<OperationDeclaration>> = BTreeMap::new();
    let mut untyped: BTreeMap<&DeclarationKey, Vec<UntypedEntry>> = BTreeMap::new();
    let mut untyped_members = Vec::new();
    let mut meaning_handles = BTreeMap::<DeclarationKey, NodeKey>::new();
    for record in &package.records {
        if matches!(
            record,
            DomainPackageRecord::RecordValueType(_)
                | DomainPackageRecord::TupleValueType(_)
                | DomainPackageRecord::EventType(_)
        ) || matches!(record, DomainPackageRecord::Enum(variant_type)
            if package.records.iter().any(|record| matches!(record,
                DomainPackageRecord::Variant(case)
                    if case.owner == variant_type.key && case.payload_type.is_some())))
        {
            let key = record.key();
            if type_identity_segment(&key.package, &key.node).is_none() {
                errors.push(broken(&key.node));
                continue;
            }
            // FR-359 item 9: the declaration key of a model record is its
            // model node's key, a function of the declaring package and the
            // node alone, so no alias or source owner enters it.
            let form = match record {
                DomainPackageRecord::RecordValueType(_) => "record_value_type",
                DomainPackageRecord::TupleValueType(_) => "tuple_value_type",
                DomainPackageRecord::EventType(_) => "event_type",
                DomainPackageRecord::Enum(_) => "variant_type",
                _ => unreachable!("the record-kind filter is exhaustive"),
            };
            let handle = model_declaration_key(
                &key.package,
                "model",
                form,
                &key.node,
                exact.bounds(),
                exact.storage(),
            )
            .map_err(stopped)?;
            meaning_handles.insert(key.clone(), handle);
        }
    }
    // The record handles of this model's own declarations, which its record
    // renames and events read.
    let own_handles = meaning_handles.clone();
    // A member of the unit's source model may name a type of a selected
    // domain package: those types resolve here as that package resolves them.
    let foreign_identities;
    let identities = if foreign.is_empty() {
        identities
    } else {
        let mut merged = identities.clone();
        for other in foreign {
            let other_package = other.view.domain_package();
            match variant_type_declarations(
                &other.view,
                &other.alias,
                exact.bounds(),
                exact.storage(),
            ) {
                Ok(declared) => {
                    for (key, declaration) in declared {
                        if let Some(owned) = other_package
                            .records
                            .iter()
                            .find(|record| record.key() == &key)
                            .map(DomainPackageRecord::key)
                        {
                            variant_shapes.insert(owned, declaration.shape());
                        }
                    }
                }
                Err(VariantTypeFault::Broken(node)) => errors.push(broken(&node)),
                Err(VariantTypeFault::Stopped(stop)) => return Err(stopped(stop)),
            }
            records.extend(
                other_package
                    .records
                    .iter()
                    .map(|record| (record.key(), record)),
            );
            merged.extend(
                other
                    .view
                    .type_identities()
                    .iter()
                    .map(|(key, id)| (key.clone(), id.clone())),
            );
            for record in &other_package.records {
                let form = match record {
                    DomainPackageRecord::RecordValueType(_) => "record_value_type",
                    DomainPackageRecord::TupleValueType(_) => "tuple_value_type",
                    DomainPackageRecord::EventType(_) => "event_type",
                    DomainPackageRecord::Enum(variant_type)
                        if other_package.records.iter().any(|record| {
                            matches!(record,
                            DomainPackageRecord::Variant(case)
                                if case.owner == variant_type.key && case.payload_type.is_some())
                        }) =>
                    {
                        "variant_type"
                    }
                    _ => continue,
                };
                let key = record.key();
                let handle = model_declaration_key(
                    &key.package,
                    "model",
                    form,
                    &key.node,
                    exact.bounds(),
                    exact.storage(),
                )
                .map_err(stopped)?;
                meaning_handles.insert(key.clone(), handle);
            }
        }
        foreign_identities = merged;
        &foreign_identities
    };
    for record in &package.records {
        match record {
            DomainPackageRecord::FieldMember(field) => {
                if matches!(
                    records.get(&field.owner),
                    Some(
                        DomainPackageRecord::RecordValueType(_)
                            | DomainPackageRecord::TupleValueType(_)
                            | DomainPackageRecord::EventType(_)
                    )
                ) {
                    continue;
                }
                // Clock is retained in the admitted domain package as a
                // model place; it is not an FSL data field in the kernel's
                // TypeEnvironment.
                if clock_place_type(&field.value_type, &records) {
                    continue;
                }
                match model_field(
                    field,
                    &records,
                    identities,
                    &meaning_handles,
                    &variant_shapes,
                    units,
                    exact,
                ) {
                    Ok(declaration) => fields.entry(&field.owner).or_default().push(declaration),
                    Err(Unmapped::Untyped(locus)) => {
                        if let Some(name) = member_identity_name(&field.owner.node, &field.key.node)
                        {
                            untyped.entry(&field.owner).or_default().push((
                                name.to_owned(),
                                UntypedKind::Field,
                                locus,
                                Vec::new(),
                            ));
                        }
                    }
                    Err(Unmapped::Unsupported) => errors.push(unsupported(&field.key.node)),
                    Err(Unmapped::Broken) => errors.push(broken(&field.key.node)),
                    Err(Unmapped::QuantityType {
                        name,
                        member_identity,
                        member_path,
                    }) => errors.push(AssemblyError {
                        cause: AssemblyCause::UnresolvedModelQuantityType {
                            name,
                            member_identity,
                            member_path,
                        },
                        span,
                    }),
                    Err(Unmapped::QuantityName(name)) => errors.push(AssemblyError {
                        cause: AssemblyCause::UnresolvedQuantityName { name },
                        span,
                    }),
                    Err(Unmapped::InDefinition) => {}
                    Err(Unmapped::Stopped(stop)) => return Err(stopped(stop)),
                }
            }
            DomainPackageRecord::OperationMember(operation) => {
                match model_operation(
                    operation,
                    &records,
                    identities,
                    &meaning_handles,
                    &variant_shapes,
                    units,
                    exact,
                ) {
                    Ok((declaration, untyped_at)) => {
                        if let (Some((locus, parameters)), Some(name)) = (
                            untyped_at,
                            member_identity_name(&operation.owner.node, &operation.key.node),
                        ) {
                            untyped.entry(&operation.owner).or_default().push((
                                name.to_owned(),
                                UntypedKind::Operation,
                                locus,
                                parameters,
                            ));
                        }
                        operations
                            .entry(&operation.owner)
                            .or_default()
                            .push(declaration)
                    }
                    Err(Unmapped::Unsupported | Unmapped::Untyped(_)) => {
                        errors.push(unsupported(&operation.key.node))
                    }
                    Err(Unmapped::Broken) => errors.push(broken(&operation.key.node)),
                    Err(Unmapped::QuantityType {
                        name,
                        member_identity,
                        member_path,
                    }) => errors.push(AssemblyError {
                        cause: AssemblyCause::UnresolvedModelQuantityType {
                            name,
                            member_identity,
                            member_path,
                        },
                        span,
                    }),
                    Err(Unmapped::QuantityName(name)) => errors.push(AssemblyError {
                        cause: AssemblyCause::UnresolvedQuantityName { name },
                        span,
                    }),
                    Err(Unmapped::InDefinition) => {}
                    Err(Unmapped::Stopped(stop)) => return Err(stopped(stop)),
                }
            }
            // State-machine clauses and context namespaces remain admitted
            // model records. They do not contribute a kernel type-environment
            // entry, but their owners/members are part of the source model
            // that this assembly arm must accept.
            DomainPackageRecord::Clause(_) | DomainPackageRecord::Namespace(_) => {}
            // These declarations are retained by the selected model view for
            // typed model-reference binding, but are not value types and do
            // not contribute a TypeEnvironment declaration.
            DomainPackageRecord::Component(_)
            | DomainPackageRecord::Endpoint(_)
            | DomainPackageRecord::Allocation(_) => {}
            // Record and event declarations are emitted as composites below;
            // their effective fields are collected from the normalized view.
            // A variant type and its cases are collected from the normalized
            // view below (FR-056 "Effective identity of a variant type").
            DomainPackageRecord::Enum(_)
            | DomainPackageRecord::Variant(_)
            | DomainPackageRecord::RecordValueType(_)
            | DomainPackageRecord::TupleValueType(_)
            | DomainPackageRecord::TuplePosition(_)
            | DomainPackageRecord::EventType(_)
            | DomainPackageRecord::ObjectType(_)
            | DomainPackageRecord::StateMachine(_)
            | DomainPackageRecord::Process(_)
            | DomainPackageRecord::PersistenceInterface(_)
            | DomainPackageRecord::ScalarType(_)
            | DomainPackageRecord::ValueBound(_)
            | DomainPackageRecord::Relationship(_)
            | DomainPackageRecord::Population(_) => {}
            // FR-230 "Units": an alias `target` or sequence `items` naming
            // no unit refuses at the type definition, used or not.
            DomainPackageRecord::SequenceType(SequenceTypeRecord {
                key,
                items: ValueTypeRef::Unit(name),
            })
            | DomainPackageRecord::OptionType(OptionTypeRecord {
                key,
                inner: ValueTypeRef::Unit(name),
            })
            | DomainPackageRecord::MapType(MapTypeRecord {
                key,
                values: ValueTypeRef::Unit(name),
                ..
            })
            | DomainPackageRecord::AliasType(AliasTypeRecord {
                key,
                target: ValueTypeRef::Unit(name),
            }) if !units.contains_key(name) => errors.push(AssemblyError {
                cause: AssemblyCause::UnresolvedModelQuantityType {
                    name: name.clone(),
                    member_identity: key.node.clone(),
                    member_path: match record {
                        DomainPackageRecord::SequenceType(_) => "TypeDefinition.items",
                        DomainPackageRecord::OptionType(_) => "TypeDefinition.inner",
                        DomainPackageRecord::MapType(_) => "TypeDefinition.values",
                        _ => "TypeDefinition.target",
                    }
                    .to_owned(),
                },
                span,
            }),
            DomainPackageRecord::SequenceType(_)
            | DomainPackageRecord::OptionType(_)
            | DomainPackageRecord::MapType(_)
            | DomainPackageRecord::AliasType(_) => {}
        }
    }
    let mut declarations = Vec::new();
    for record in &package.records {
        // FR-208 state-machine meanings bind through the same checked object
        // type surface as ordinary object types. Their states and transitions
        // remain source records; only their declared type and owner-linked
        // fields/operations participate in this assembly seam.
        let (key, supertypes): (&DeclarationKey, &[DeclarationKey]) = match record {
            DomainPackageRecord::ObjectType(object) => (&object.key, &object.supertypes[..]),
            DomainPackageRecord::StateMachine(machine) => (&machine.key, &machine.supertypes[..]),
            DomainPackageRecord::Process(process) => (&process.key, &process.supertypes[..]),
            DomainPackageRecord::PersistenceInterface(interface) => (&interface.key, &[]),
            _ => continue,
        };
        let (Some(artifact), Some(identity)) = (
            type_identity_segment(&key.package, &key.node),
            identities.get(key),
        ) else {
            errors.push(broken(&key.node));
            continue;
        };
        let mut effective_supertypes = Vec::with_capacity(supertypes.len());
        for supertype in supertypes {
            match identities.get(supertype) {
                Some(id) => effective_supertypes.push(id.clone()),
                None => errors.push(broken(&supertype.node)),
            }
        }
        if let Some(declared) = operations.remove(key) {
            construct::declare_operations(table, identity.clone(), declared);
        }
        for (name, kind, locus, parameters) in untyped.remove(key).unwrap_or_default() {
            untyped_members.push(UntypedMember {
                owner: identity.clone(),
                owner_name: artifact.to_owned(),
                name,
                kind,
                locus,
                parameters,
            });
        }
        declarations.push(
            ObjectTypeDeclaration::new(
                identity.clone(),
                super::source_model::qualified(alias, artifact),
                fields.remove(key).unwrap_or_default(),
            )
            .with_supertypes(effective_supertypes),
        );
    }
    // An operation whose owner is no object type: a broken record (every
    // operation record is read from inside an object type's own
    // `operations[]`, so its owner always resolves here unless I1 is
    // broken).
    for (owner, _) in operations {
        errors.push(broken(&owner.node));
    }
    // A field whose owner is no object type: its owner is a record value
    // type, already refused above, or a broken record.
    for (owner, _) in fields {
        if !matches!(
            records.get(owner),
            Some(DomainPackageRecord::RecordValueType(_) | DomainPackageRecord::EventType(_))
        ) {
            errors.push(broken(&owner.node));
        }
    }
    let mut composites = Vec::new();
    for record in &package.records {
        if !matches!(
            record,
            DomainPackageRecord::RecordValueType(_) | DomainPackageRecord::EventType(_)
        ) {
            continue;
        }
        let key = record.key();
        let Some(handle) = meaning_handles.get(key) else {
            continue;
        };
        let Some(artifact) = type_identity_segment(&key.package, &key.node) else {
            continue;
        };
        let Some(effective_type) = identities.get(key) else {
            errors.push(broken(&key.node));
            continue;
        };
        let mut declared_fields = Vec::new();
        let mut effective_fields: Vec<_> = model
            .view
            .declarations()
            .members_of(effective_type)
            .filter(|entry| entry.visible())
            .filter_map(|entry| match records.get(entry.original()) {
                Some(DomainPackageRecord::FieldMember(field)) => Some(field),
                Some(_) | None => None,
            })
            .collect();
        effective_fields.sort_by(|left, right| left.key.cmp(&right.key));
        // A record's clock fields are places, not data (FR-230 "Records,
        // tuples and unions"): its declaration lists the data fields only.
        effective_fields.retain(|field| !clock_place_type(&field.value_type, &records));
        for field in effective_fields {
            match model_field(
                field,
                &records,
                identities,
                &meaning_handles,
                &variant_shapes,
                units,
                exact,
            ) {
                // A record's declaration holds its effective fields; the
                // field a redefinition replaces is hidden in the view, so the
                // declaration carries no `redefines` link of its own (the
                // kernel admits one only on an object type's field).
                Ok(field) => declared_fields.push(FieldDeclaration::new(
                    field.name(),
                    field
                        .value_type()
                        .checked_copy(exact.bounds(), exact.storage())
                        .map_err(stopped)?,
                    field.presence(),
                )),
                Err(Unmapped::Unsupported | Unmapped::Untyped(_)) => {
                    errors.push(unsupported(&field.key.node))
                }
                Err(Unmapped::Broken) => errors.push(broken(&field.key.node)),
                Err(Unmapped::QuantityType {
                    name,
                    member_identity,
                    member_path,
                }) => errors.push(AssemblyError {
                    cause: AssemblyCause::UnresolvedModelQuantityType {
                        name,
                        member_identity,
                        member_path,
                    },
                    span,
                }),
                Err(Unmapped::QuantityName(name)) => errors.push(AssemblyError {
                    cause: AssemblyCause::UnresolvedQuantityName { name },
                    span,
                }),
                Err(Unmapped::InDefinition) => {}
                Err(Unmapped::Stopped(stop)) => return Err(stopped(stop)),
            }
        }
        let declared_supertypes: &[DeclarationKey] = match record {
            DomainPackageRecord::RecordValueType(record) => &record.supertypes,
            DomainPackageRecord::EventType(event) => &event.supertypes,
            _ => &[],
        };
        let mut composite_supertypes = Vec::with_capacity(declared_supertypes.len());
        for supertype in declared_supertypes {
            match meaning_handles.get(supertype) {
                Some(general) => composite_supertypes.push(general.clone()),
                None => errors.push(broken(&supertype.node)),
            }
        }
        composites.push(
            CompositeDeclaration::new(
                handle.clone(),
                super::source_model::qualified(alias, artifact),
                CompositeShape::Record(declared_fields),
            )
            .with_supertypes(composite_supertypes),
        );
    }
    for record in &package.records {
        let DomainPackageRecord::TupleValueType(tuple) = record else {
            continue;
        };
        let Some(handle) = meaning_handles.get(&tuple.key).cloned() else {
            errors.push(broken(&tuple.key.node));
            continue;
        };
        let Some(artifact) = type_identity_segment(&tuple.key.package, &tuple.key.node) else {
            errors.push(broken(&tuple.key.node));
            continue;
        };
        let mut positions: Vec<_> = package
            .records
            .iter()
            .filter_map(|record| match record {
                DomainPackageRecord::TuplePosition(position) if position.owner == tuple.key => {
                    Some(position)
                }
                _ => None,
            })
            .collect();
        positions.sort_by_key(|position| position.ordinal);
        let mut elements = Vec::with_capacity(positions.len());
        for position in positions {
            if clock_place_type(&position.value_type, &records) {
                continue;
            }
            match model_value_type(
                &position.value_type,
                Multiplicity {
                    lower: 1,
                    upper: Some(1),
                    ordered: false,
                    unique: true,
                },
                &records,
                identities,
                &meaning_handles,
                &variant_shapes,
                units,
                exact,
            ) {
                Ok(value_type) => elements.push(value_type),
                Err(Unmapped::Unsupported | Unmapped::Untyped(_) | Unmapped::InDefinition) => {
                    errors.push(unsupported(&position.key.node))
                }
                Err(Unmapped::Broken) => errors.push(broken(&position.key.node)),
                Err(Unmapped::QuantityType {
                    name,
                    member_identity,
                    member_path,
                }) => errors.push(AssemblyError {
                    cause: AssemblyCause::UnresolvedModelQuantityType {
                        name,
                        member_identity,
                        member_path,
                    },
                    span,
                }),
                Err(Unmapped::QuantityName(name)) => errors.push(AssemblyError {
                    cause: AssemblyCause::UnresolvedQuantityName { name },
                    span,
                }),
                Err(Unmapped::Stopped(stop)) => return Err(stopped(stop)),
            }
        }
        composites.push(CompositeDeclaration::new(
            handle,
            super::source_model::qualified(alias, artifact),
            CompositeShape::Tuple(elements),
        ));
    }
    for record in &package.records {
        let DomainPackageRecord::Enum(variant_type) = record else {
            continue;
        };
        let mut cases: Vec<_> = package
            .records
            .iter()
            .filter_map(|record| match record {
                DomainPackageRecord::Variant(case) if case.owner == variant_type.key => Some(case),
                _ => None,
            })
            .collect();
        cases.sort_by(|left, right| left.case.as_bytes().cmp(right.case.as_bytes()));
        if !cases.iter().any(|case| case.payload_type.is_some()) {
            continue;
        }
        let Some(handle) = meaning_handles.get(&variant_type.key).cloned() else {
            errors.push(broken(&variant_type.key.node));
            continue;
        };
        let mut members = Vec::with_capacity(cases.len());
        for case in cases {
            let mut payload = Vec::new();
            if let Some(payload_type) = case
                .payload_type
                .as_ref()
                .filter(|payload| !clock_place_type(payload, &records))
            {
                match model_value_type(
                    payload_type,
                    Multiplicity {
                        lower: 1,
                        upper: Some(1),
                        ordered: false,
                        unique: true,
                    },
                    &records,
                    identities,
                    &meaning_handles,
                    &variant_shapes,
                    units,
                    exact,
                ) {
                    Ok(value_type) => payload.push(value_type),
                    Err(Unmapped::Unsupported | Unmapped::Untyped(_)) => {
                        errors.push(unsupported(&case.key.node))
                    }
                    Err(Unmapped::Broken) => errors.push(broken(&case.key.node)),
                    Err(Unmapped::QuantityType {
                        name,
                        member_identity,
                        member_path,
                    }) => errors.push(AssemblyError {
                        cause: AssemblyCause::UnresolvedModelQuantityType {
                            name,
                            member_identity,
                            member_path,
                        },
                        span,
                    }),
                    Err(Unmapped::QuantityName(name)) => errors.push(AssemblyError {
                        cause: AssemblyCause::UnresolvedQuantityName { name },
                        span,
                    }),
                    Err(Unmapped::InDefinition) => {}
                    Err(Unmapped::Stopped(stop)) => return Err(stopped(stop)),
                }
            }
            match exact.identifier(&case.case).map_err(stopped)? {
                Some(identifier) => {
                    members.push(UnionMemberDeclaration::resolved(identifier, payload))
                }
                None => errors.push(error(AssemblyCause::handle(
                    NodeKeyRefusal::InvalidQualifiedNameSegment {
                        segment: case.case.clone(),
                    },
                ))),
            }
        }
        composites.push(CompositeDeclaration::new(
            handle,
            super::source_model::qualified(alias, &variant_type.name),
            CompositeShape::Union(members),
        ));
    }
    let mut model_records = record_renames(model, &records, &own_handles);
    for record in &package.records {
        let DomainPackageRecord::TupleValueType(tuple) = record else {
            continue;
        };
        let Some(handle) = meaning_handles.get(&tuple.key) else {
            continue;
        };
        let projection =
            crate::model::domain_package::tuple_data_projection(&package.records, &tuple.key);
        model_records.declare_tuple_positions(handle.clone(), projection);
    }
    for (key, handle) in &own_handles {
        if matches!(records.get(key), Some(DomainPackageRecord::EventType(_))) {
            model_records.declare_event(handle.clone());
        }
    }
    let relationships = relationship_declarations(package, identities, &declarations);
    // Scalar and alias types are declared type names too. Resolve an alias
    // through its admitted target, just as a member typed by it is resolved;
    // model constraints retain their separate member-bound authority.
    let one_one = Multiplicity {
        lower: 1,
        upper: Some(1),
        ordered: false,
        unique: true,
    };
    let model_aliases: Vec<(String, crate::value::member::TypeArgumentAlias)> = package
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::AliasType(alias_type) => {
                let key = &alias_type.key;
                let artifact = type_identity_segment(&key.package, &key.node)?;
                Some((
                    super::source_model::qualified(alias, artifact),
                    crate::value::member::TypeArgumentAlias {
                        package: key.package.clone(),
                        node: key.node.clone(),
                    },
                ))
            }
            _ => None,
        })
        .collect();
    let scalars: Vec<(String, ValueType)> = package
        .records
        .iter()
        .filter(|record| {
            matches!(
                record,
                DomainPackageRecord::ScalarType(_) | DomainPackageRecord::AliasType(_)
            )
        })
        .filter_map(|record| {
            let key = record.key();
            let artifact = type_identity_segment(&key.package, &key.node)?;
            let value_type = model_value_type(
                &ValueTypeRef::Package(key.clone()),
                one_one,
                &records,
                identities,
                &meaning_handles,
                &variant_shapes,
                units,
                exact,
            );
            match value_type {
                Ok(value_type) => Some(Ok((
                    super::source_model::qualified(alias, artifact),
                    value_type,
                ))),
                Err(Unmapped::Stopped(stop)) => Some(Err(stop)),
                Err(_) => None,
            }
        })
        .collect::<Result<_, Stop>>()
        .map_err(stopped)?;
    if errors.is_empty() {
        Ok(ModelTypes {
            objects: declarations,
            composites,
            variant_types,
            scalars,
            model_aliases,
            model_records,
            relationships,
            untyped_members,
            handles: meaning_handles,
        })
    } else {
        Err(errors)
    }
}

/// The relationships of `package` between two of its object types (FR-363),
/// each end by the effective identity of the object type it names. A
/// relationship an end of which names no object type of the type environment
/// (a systems connection between endpoints) is no navigation of an object
/// reference, so it is not collected.
fn relationship_declarations(
    package: &DomainPackage,
    identities: &BTreeMap<DeclarationKey, EffectiveId>,
    objects: &[ObjectTypeDeclaration],
) -> Vec<RelationshipDeclaration> {
    let object = |key: &DeclarationKey| {
        let identity = identities.get(key)?.clone();
        objects
            .iter()
            .any(|declared| declared.key() == identity)
            .then_some(identity)
    };
    package
        .records
        .iter()
        .filter_map(|record| {
            let DomainPackageRecord::Relationship(relationship) = record else {
                return None;
            };
            let end = |end: &RelationshipEnd, object: EffectiveId| EndDeclaration {
                object,
                role: end.role.clone(),
                multiplicity: end.multiplicity,
            };
            let source = object(&relationship.source.type_identity)?;
            let target = object(&relationship.target.type_identity)?;
            Some(RelationshipDeclaration {
                key: relationship.key.clone(),
                direction: relationship.direction,
                source: end(&relationship.source, source),
                target: end(&relationship.target, target),
            })
        })
        .collect()
}

/// Where each record keeps the fields its ancestors name (FR-359 item 2).
///
/// A record's declaration holds its effective fields. The one that redefines
/// an inherited field (FR-082) takes its slot, possibly under another name,
/// and the redefined field is hidden. A read typed at an ancestor names the
/// ancestor's field, so each record lists, for every ancestor field one of
/// its own fields redefines (transitively) under a different name, that own
/// name. An unrenamed field needs no entry: it is found by its name.
fn record_renames(
    model: &SelectedModel,
    records: &BTreeMap<&DeclarationKey, &DomainPackageRecord>,
    handles: &BTreeMap<DeclarationKey, NodeKey>,
) -> ModelRecords {
    let identities = model.view.type_identities();
    let effective_fields = |declaration: &DeclarationKey| -> Vec<&FieldMemberRecord> {
        let Some(effective_type) = identities.get(declaration) else {
            return Vec::new();
        };
        model
            .view
            .declarations()
            .members_of(effective_type)
            .filter(|entry| entry.visible())
            .filter_map(|entry| match records.get(entry.original()) {
                Some(DomainPackageRecord::FieldMember(field)) => Some(field),
                Some(_) | None => None,
            })
            .collect()
    };
    let supertypes = |declaration: &DeclarationKey| -> &[DeclarationKey] {
        match records.get(declaration) {
            Some(DomainPackageRecord::RecordValueType(record)) => &record.supertypes,
            Some(DomainPackageRecord::EventType(event)) => &event.supertypes,
            _ => &[],
        }
    };
    fn name_of(field: &FieldMemberRecord) -> Option<&str> {
        member_identity_name(&field.owner.node, &field.key.node)
    }
    let mut slots = ModelRecords::default();
    for (declaration, handle) in handles {
        let own: Vec<&FieldMemberRecord> = effective_fields(declaration)
            .into_iter()
            .filter(|field| field.redefines.is_some())
            .collect();
        if own.is_empty() {
            continue;
        }
        let mut ancestors = Vec::new();
        let mut pending: Vec<&DeclarationKey> = supertypes(declaration).iter().collect();
        while let Some(ancestor) = pending.pop() {
            if !ancestors.contains(&ancestor) {
                ancestors.push(ancestor);
                pending.extend(supertypes(ancestor));
            }
        }
        for field in own {
            let Some(own_name) = name_of(field) else {
                continue;
            };
            let mut chain = vec![&field.key];
            let mut next = field.redefines.as_ref();
            while let Some(target) = next {
                if chain.contains(&target) {
                    break;
                }
                chain.push(target);
                next = match records.get(target) {
                    Some(DomainPackageRecord::FieldMember(redefined)) => {
                        redefined.redefines.as_ref()
                    }
                    _ => None,
                };
            }
            for ancestor in &ancestors {
                let Some(read_at) = handles.get(*ancestor) else {
                    continue;
                };
                for inherited in effective_fields(ancestor) {
                    let Some(name) = name_of(inherited) else {
                        continue;
                    };
                    if chain.contains(&&inherited.key) && name != own_name {
                        slots.rename(handle.clone(), read_at.clone(), name, own_name);
                    }
                }
            }
        }
    }
    slots
}

/// Why a domain package field has no type environment field.
#[derive(Debug)]
enum Unmapped {
    /// No kernel type or presence represents it.
    Unsupported,
    /// A `ix://filament/unit/<name>` reference has no unit in the compiling unit.
    QuantityName(String),
    /// An unresolved unit in a model typeRef with its source contract path.
    QuantityType {
        name: String,
        member_identity: String,
        member_path: String,
    },
    /// A bare native `Text`, `Rational` or `Decimal`, which has no checked
    /// type (FR-056-AC-43); the callers name where it was written.
    Untyped(String),
    /// A key the admitted view does not resolve: a broken invariant of I1.
    Broken,
    /// A unit reference of an alias or sequence the member is typed by
    /// names no unit: refused once, at that type definition.
    InDefinition,
    /// The kernel stopped building the type: cancellation, a limit or the
    /// storage bound, never a verdict on the member.
    Stopped(Stop),
}

impl From<Stop> for Unmapped {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// `field` as an object type's field: named by its member name, typed by
/// its value type and multiplicity, and made `Optional` exactly when the
/// domain package's own `presence` is `optional` -- never by a lower bound
/// of `0` (FSpec's `model-complete.md` Presence row: "a lower bound of `0`
/// makes an empty collection legal and never makes a field optional").
/// `[1, 1]` gives the element type `E`; any other multiplicity gives the
/// collection its `ordered`/`unique` flags name (`Set`, `Bag`, `Sequence`
/// or `OrderedSet`), bounded when the upper bound is finite, and unbounded
/// only when the lower bound is `0` -- an unbounded multiplicity with a
/// lower bound above `0` has no kernel type (FSpec FR-322's "Model-owned
/// members" step 4). The returned declaration's own `value_type` is always the
/// unwrapped element or collection type; `check`'s `attribute`/`field`
/// readers wrap it in `Option` from `presence()` alone, as they already do
/// for every other `FieldDeclaration`.
/// A domain package's `value_type`/`multiplicity` pair as a kernel
/// [`ValueType`] (FR-056's field rule, reused by [`model_field`] and
/// [`model_operation`] for a parameter's or a result's own value type,
/// FR-103): a native `Boolean`/`Integer`, a scalar type as its `Int[lower,
/// upper]`, an object type as `Reference<M::T>`. `[1, 1]` gives the
/// element type `E`; any other multiplicity gives the collection its
/// `ordered`/`unique` flags name (`Set`, `Bag`, `Sequence` or
/// `OrderedSet`), bounded when the upper bound is finite, and unbounded
/// only when the lower bound is `0` -- an unbounded multiplicity with a
/// lower bound above `0` has no kernel type (FSpec FR-322's "Model-owned
/// members" step 4).
#[allow(clippy::too_many_arguments)]
fn model_value_type(
    value_type: &ValueTypeRef,
    multiplicity: Multiplicity,
    records: &BTreeMap<&DeclarationKey, &DomainPackageRecord>,
    identities: &BTreeMap<DeclarationKey, EffectiveId>,
    meaning_handles: &BTreeMap<DeclarationKey, NodeKey>,
    variant_shapes: &BTreeMap<&DeclarationKey, EnumShape>,
    units: &BTreeMap<String, filament_exact::UnitId>,
    exact: Exact<'_>,
) -> Result<ValueType, Unmapped> {
    fsl_foundation::walk::fold(
        &mut MappedType {
            records,
            identities,
            meaning_handles,
            variant_shapes,
            units,
            exact,
        },
        (value_type, multiplicity),
    )
}

/// The checked type of a native reference, named directly or through a
/// package value type's target.
#[implements("FR-056-AC-43", "FR-056-AC-63")]
fn model_native_value_type(
    native: NativeValueType,
    units: &BTreeMap<String, filament_exact::UnitId>,
) -> Result<ValueType, Unmapped> {
    Ok(match native {
        NativeValueType::Boolean => ValueType::Boolean,
        NativeValueType::Integer => ValueType::Integer,
        NativeValueType::Uuid => ValueType::Uuid,
        NativeValueType::Timestamp => ValueType::Timestamp,
        NativeValueType::Duration => ValueType::Quantity(
            units
                .get("s")
                .ok_or_else(|| Unmapped::QuantityName("s".to_owned()))?
                .clone(),
        ),
        NativeValueType::Bytes => ValueType::Bytes,
        NativeValueType::JsonObject => ValueType::JsonObject,
        NativeValueType::Float32 => {
            ValueType::Float(FloatType::new(IeeeWidth::Binary32, RoundingMode::Exact))
        }
        NativeValueType::Float64 => {
            ValueType::Float(FloatType::new(IeeeWidth::Binary64, RoundingMode::Exact))
        }
        NativeValueType::String => ValueType::String,
        NativeValueType::Rational | NativeValueType::Decimal | NativeValueType::Text => {
            return Err(Unmapped::Untyped(String::new()));
        }
    })
}

/// The inputs of [`model_value_type`]'s walk over the package type graph
/// (FR-356 Behavior 5: no native recursion per level of the type).
struct MappedType<'a> {
    records: &'a BTreeMap<&'a DeclarationKey, &'a DomainPackageRecord>,
    identities: &'a BTreeMap<DeclarationKey, EffectiveId>,
    meaning_handles: &'a BTreeMap<DeclarationKey, NodeKey>,
    variant_shapes: &'a BTreeMap<&'a DeclarationKey, EnumShape>,
    units: &'a BTreeMap<String, filament_exact::UnitId>,
    exact: Exact<'a>,
}

/// What an open node of [`MappedType`] keeps until its children finish.
enum MappedFrame<'a> {
    /// A sequence or alias chain: its one child is the unaliased type, and
    /// `sequences` nested sequences wrap it.
    Wrapped {
        sequences: usize,
        multiplicity: Multiplicity,
    },
    /// A package option type: its one child is the payload.
    Option { multiplicity: Multiplicity },
    /// A package map type: the children are the key type (unless the key is
    /// a native `Text`, which is `key`) and then the value type.
    Map {
        map: &'a MapTypeRecord,
        multiplicity: Multiplicity,
        key_source: MapKeySource,
        bound: Option<CardinalityBound>,
    },
}

/// Where a package map's checked key type comes from.
#[derive(Clone, Copy)]
enum MapKeySource {
    /// The native text key maps directly to the kernel's `String` type.
    NativeText,
    /// The key child has not been folded yet.
    ChildPending,
    /// The key child has been folded into `kids`.
    ChildReady,
}

/// A package map type's declared entry-count bound.
fn map_bound(map: &MapTypeRecord) -> Result<Option<CardinalityBound>, Unmapped> {
    match map.upper {
        Some(upper) => Ok(Some(
            CardinalityBound::new(map.lower, upper).map_err(|_| Unmapped::Broken)?,
        )),
        None => Ok(None),
    }
}

impl<'a> fsl_foundation::walk::Fold for MappedType<'a> {
    type Node = (&'a ValueTypeRef, Multiplicity);
    type Frame = MappedFrame<'a>;
    type Out = ValueType;
    type Err = Unmapped;

    #[implements("FR-056-AC-63", "FR-356-AC-11")]
    fn enter(
        &mut self,
        (value_type, multiplicity): Self::Node,
        kids: &mut fsl_foundation::walk::Kids<'_, '_, Self::Node>,
    ) -> Result<fsl_foundation::walk::Entered<Self::Frame, ValueType>, Unmapped> {
        use fsl_foundation::walk::Entered;

        let Self {
            records,
            identities,
            meaning_handles,
            variant_shapes,
            units,
            exact,
        } = *self;
        let single = Multiplicity {
            lower: 1,
            upper: Some(1),
            ordered: false,
            unique: true,
        };
        // A package sequence type is the sequence of its items (FSpec FR-154),
        // a chain of them nested sequences, and a package alias the type it
        // aliases; one that returns to a type it passed is broken.
        let (items, sequences) =
            unaliased(value_type, |key| records.get(key).copied()).ok_or(Unmapped::Broken)?;
        if !std::ptr::eq(items, value_type) {
            kids.push((items, single));
            return Ok(Entered::Open(MappedFrame::Wrapped {
                sequences,
                multiplicity,
            }));
        }
        let element = match value_type {
            ValueTypeRef::Clock => return Err(Unmapped::Unsupported),
            ValueTypeRef::Resolved(value_type) => {
                return Ok(Entered::Done(with_multiplicity(
                    value_type.checked_copy(exact.bounds(), exact.storage())?,
                    multiplicity,
                    exact,
                )?));
            }
            ValueTypeRef::Native(native) => model_native_value_type(*native, units)?,
            ValueTypeRef::Unit(name) => ValueType::Quantity(
                units
                    .get(name)
                    .ok_or_else(|| Unmapped::QuantityName(name.clone()))?
                    .clone(),
            ),
            ValueTypeRef::Package(key) => match records.get(key) {
                Some(DomainPackageRecord::ObjectType(_)) => {
                    ValueType::Reference(identities.get(key).ok_or(Unmapped::Broken)?.clone())
                }
                Some(
                    DomainPackageRecord::RecordValueType(_)
                    | DomainPackageRecord::TupleValueType(_)
                    | DomainPackageRecord::EventType(_),
                ) => {
                    ValueType::Composite(meaning_handles.get(key).ok_or(Unmapped::Broken)?.clone())
                }
                Some(DomainPackageRecord::ScalarType(scalar)) => match &scalar.domain {
                    ScalarValueDomain::Integer { lower, upper } => {
                        let (lower, upper) = (Integer::from(*lower), Integer::from(*upper));
                        if exact.less(&upper, &lower)? {
                            return Err(Unmapped::Unsupported);
                        }
                        ValueType::Int(IntegerInterval::construct(
                            lower,
                            upper,
                            exact.bounds(),
                            exact.storage(),
                        )?)
                    }
                    ScalarValueDomain::Text(text) => ValueType::Text(*text),
                    // FSpec FR-322-AC-44: ill bounds or a profile outside the
                    // six give the member no type.
                    ScalarValueDomain::UncheckedText { .. } => {
                        return Err(Unmapped::Untyped(String::new()));
                    }
                    ScalarValueDomain::Decimal(decimal) => {
                        ValueType::Decimal(decimal.checked_copy(exact.bounds(), exact.storage())?)
                    }
                    ScalarValueDomain::Rational {
                        domain: Some(domain),
                        unit: None,
                    } => ValueType::Rational(domain.checked_copy(exact.bounds(), exact.storage())?),
                    ScalarValueDomain::Rational {
                        domain: Some(domain),
                        unit: Some(name),
                    } => {
                        let unit = units
                            .get(name)
                            .ok_or_else(|| Unmapped::QuantityName(name.clone()))?
                            .clone();
                        ValueType::carried_quantity(
                            CarriedQuantityType::new(
                                unit,
                                QuantityCarrier::Rational(
                                    domain.checked_copy(exact.bounds(), exact.storage())?,
                                ),
                            ),
                            exact.bounds(),
                            exact.storage(),
                        )?
                    }
                    // FR-505-AC-6: a Rational value type with no constraints
                    // has no checked type, as a bare native Rational has none.
                    ScalarValueDomain::Rational { domain: None, .. } => {
                        return Err(Unmapped::Untyped(String::new()));
                    }
                    ScalarValueDomain::Native(native) => model_native_value_type(*native, units)?,
                },
                Some(DomainPackageRecord::OptionType(option)) => {
                    let (inner, sequences) =
                        unaliased(&option.inner, |key| records.get(key).copied())
                            .ok_or(Unmapped::Unsupported)?;
                    // Option cannot directly wrap another option or a clock
                    // place, including through aliases. A sequence boundary is
                    // a real value type boundary, so Sequence<Option<T>> remains
                    // valid as the payload of a different option.
                    if sequences == 0
                        && (matches!(inner, ValueTypeRef::Clock)
                            || matches!(inner, ValueTypeRef::Package(key)
                                if matches!(records.get(key), Some(DomainPackageRecord::OptionType(_)))))
                    {
                        return Err(Unmapped::Unsupported);
                    }
                    kids.push((&option.inner, single));
                    return Ok(Entered::Open(MappedFrame::Option { multiplicity }));
                }
                Some(DomainPackageRecord::MapType(map)) => {
                    // A package map type declares its key type, value type and
                    // entry-count bound (FSpec FR-154 "Map types").
                    //
                    // A native `Text` key (no bounds, no profile) is keyed by its
                    // exact Unicode scalar sequence as a `String` key is (FSpec
                    // FR-154 "Map types", FR-144): it is the key type only, a
                    // member typed bare `Text` still has no type. Float keys are
                    // still rejected by `MapType`'s canonical key rules.
                    let mut named = &map.keys;
                    let mut native_key = None;
                    for _ in 0..=records.len() {
                        match named {
                            ValueTypeRef::Native(native) => {
                                native_key = Some(*native);
                                break;
                            }
                            ValueTypeRef::Package(alias) => match records.get(alias) {
                                Some(DomainPackageRecord::AliasType(alias)) => {
                                    named = &alias.target
                                }
                                Some(DomainPackageRecord::ScalarType(scalar)) => {
                                    if let ScalarValueDomain::Native(native) = &scalar.domain {
                                        native_key = Some(*native);
                                    }
                                    break;
                                }
                                _ => break,
                            },
                            _ => break,
                        }
                    }
                    if matches!(native_key, Some(NativeValueType::Text)) {
                        let bound = map_bound(map)?;
                        kids.push((&map.values, single));
                        return Ok(Entered::Open(MappedFrame::Map {
                            map,
                            multiplicity,
                            key_source: MapKeySource::NativeText,
                            bound,
                        }));
                    } else if matches!(
                        native_key,
                        Some(NativeValueType::Float32 | NativeValueType::Float64)
                    ) {
                        return Err(Unmapped::Unsupported);
                    }
                    // The bound is read after the key type resolved and before
                    // the value type does, as the recursive body did.
                    kids.push((&map.keys, single));
                    kids.push((&map.values, single));
                    return Ok(Entered::Open(MappedFrame::Map {
                        map,
                        multiplicity,
                        key_source: MapKeySource::ChildPending,
                        bound: None,
                    }));
                }
                // FR-360 item 3: a payload-free variant type is its enum type,
                // never a `Reference`. Payload-bearing variants use their union
                // composite handle instead.
                Some(DomainPackageRecord::Enum(_)) => match variant_shapes.get(key) {
                    Some(shape) => ValueType::Enum(shape.clone()),
                    None => ValueType::Composite(
                        meaning_handles
                            .get(key)
                            .ok_or(Unmapped::Unsupported)?
                            .clone(),
                    ),
                },
                Some(_) => return Err(Unmapped::Unsupported),
                None => return Err(Unmapped::Broken),
            },
        };
        Ok(Entered::Done(with_multiplicity(
            element,
            multiplicity,
            exact,
        )?))
    }

    fn after_child(
        &mut self,
        frame: &mut Self::Frame,
        _child: &ValueType,
    ) -> Result<fsl_foundation::walk::Flow, Unmapped> {
        if let MappedFrame::Map {
            map,
            bound,
            key_source,
            ..
        } = frame
        {
            if matches!(key_source, MapKeySource::ChildPending) {
                *key_source = MapKeySource::ChildReady;
                *bound = map_bound(map)?;
            }
        }
        Ok(fsl_foundation::walk::Flow::Continue)
    }

    #[implements("FR-356-AC-11")]
    fn exit(&mut self, frame: Self::Frame, kids: &mut [ValueType]) -> Result<ValueType, Unmapped> {
        let exact = self.exact;
        // The child values are moved out; `Boolean` is the cheap stand-in.
        let last = kids.len().saturating_sub(1);
        let mut take = |at: usize| std::mem::replace(&mut kids[at], ValueType::Boolean);
        match frame {
            MappedFrame::Wrapped {
                sequences,
                multiplicity,
            } => {
                let mut element = take(0);
                for _ in 0..sequences {
                    element = ValueType::collection(
                        CollectionType::new(CollectionKind::Sequence, element, None),
                        exact.bounds(),
                        exact.storage(),
                    )?;
                }
                with_multiplicity(element, multiplicity, exact)
            }
            MappedFrame::Option { multiplicity } => {
                let option = ValueType::option(take(0), exact.bounds(), exact.storage())?;
                with_multiplicity(option, multiplicity, exact)
            }
            MappedFrame::Map {
                multiplicity,
                key_source,
                bound,
                ..
            } => {
                let key_type = match key_source {
                    MapKeySource::NativeText => ValueType::String,
                    MapKeySource::ChildReady => take(0),
                    MapKeySource::ChildPending => return Err(Unmapped::Broken),
                };
                let values = take(last);
                let map = filament_exact::MapType::new(key_type, values, bound)
                    .map_err(|_| Unmapped::Unsupported)?;
                let map = ValueType::map(map, exact.bounds(), exact.storage())?;
                with_multiplicity(map, multiplicity, exact)
            }
        }
    }
}

/// A single clock place, read through aliases without crossing a collection.
fn clock_place_type(
    value_type: &ValueTypeRef,
    records: &BTreeMap<&DeclarationKey, &DomainPackageRecord>,
) -> bool {
    let mut current = value_type;
    loop {
        match unaliased(current, |key| records.get(key).copied()) {
            Some((ValueTypeRef::Clock, _)) => return true,
            Some((ValueTypeRef::Package(key), 0)) => match records.get(key) {
                Some(DomainPackageRecord::SequenceType(sequence)) => current = &sequence.items,
                Some(DomainPackageRecord::MapType(map)) => current = &map.values,
                _ => return false,
            },
            _ => return false,
        }
    }
}

/// `element` held by a member of `multiplicity`: itself for `[1, 1]`, else
/// the collection the multiplicity's order and uniqueness name.
fn with_multiplicity(
    element: ValueType,
    multiplicity: Multiplicity,
    exact: Exact<'_>,
) -> Result<ValueType, Unmapped> {
    Ok(match (multiplicity.lower, multiplicity.upper) {
        (1, Some(1)) => element,
        (lower, upper) => {
            let kind = match (multiplicity.ordered, multiplicity.unique) {
                (true, true) => CollectionKind::OrderedSet,
                (true, false) => CollectionKind::Sequence,
                (false, true) => CollectionKind::Set,
                (false, false) => CollectionKind::Bag,
            };
            let bound = match upper {
                Some(upper) => {
                    Some(CardinalityBound::new(lower, upper).map_err(|_| Unmapped::Unsupported)?)
                }
                None if lower == 0 => None,
                None => return Err(Unmapped::Unsupported),
            };
            ValueType::collection(
                CollectionType::new(kind, element, bound),
                exact.bounds(),
                exact.storage(),
            )?
        }
    })
}

/// `field` as an object type's field: named by its member name, typed by
/// [`model_value_type`], and made `Optional` exactly when the domain
/// package's own `presence` is `optional` -- never by a lower bound of `0`
/// (FSpec's `model-complete.md` Presence row: "a lower bound of `0` makes
/// an empty collection legal and never makes a field optional"). The
/// returned declaration's own `value_type` is always the unwrapped element
/// or collection type; `check`'s `attribute`/`field` readers wrap it in
/// `Option` from `presence()` alone, as they already do for every other
/// `FieldDeclaration`.
fn model_field(
    field: &FieldMemberRecord,
    records: &BTreeMap<&DeclarationKey, &DomainPackageRecord>,
    identities: &BTreeMap<DeclarationKey, EffectiveId>,
    meaning_handles: &BTreeMap<DeclarationKey, NodeKey>,
    variant_shapes: &BTreeMap<&DeclarationKey, EnumShape>,
    units: &BTreeMap<String, filament_exact::UnitId>,
    exact: Exact<'_>,
) -> Result<FieldDeclaration, Unmapped> {
    let name = member_identity_name(&field.owner.node, &field.key.node).ok_or(Unmapped::Broken)?;
    let value_type = model_value_type(
        &field.value_type,
        field.multiplicity,
        records,
        identities,
        meaning_handles,
        variant_shapes,
        units,
        exact,
    )
    .map_err(|error| match error {
        Unmapped::QuantityName(_) if matches!(field.value_type, ValueTypeRef::Package(_)) => {
            Unmapped::InDefinition
        }
        Unmapped::QuantityName(name) => Unmapped::QuantityType {
            name,
            member_identity: field.key.node.clone(),
            member_path: "Field.typeRef".to_owned(),
        },
        Unmapped::Untyped(_) => Unmapped::Untyped("Field.typeRef".to_owned()),
        error => error,
    })?;
    let declaration = FieldDeclaration::new(name, value_type, field.presence);
    let Some(target) = &field.redefines else {
        return Ok(declaration);
    };
    let Some(DomainPackageRecord::FieldMember(redefined)) = records.get(target) else {
        return Err(Unmapped::Unsupported);
    };
    let owner = identities.get(&redefined.owner).ok_or(Unmapped::Broken)?;
    let redefined_name =
        member_identity_name(&redefined.owner.node, &redefined.key.node).ok_or(Unmapped::Broken)?;
    Ok(declaration.with_redefines(FieldRef::new(owner.clone(), redefined_name)))
}

/// `operation` as an object type's operation (FR-103): named by its member
/// name, its parameters and result typed by [`model_value_type`] (FR-056's
/// field rule), and its effect frame carried unchanged -- I1 already
/// resolved every key it names against the whole domain package
/// (`resolve_effect`), so the assembler does no further resolution over it.
/// One member of no checked type: its name, kind, the locus of its type
/// reference and, for an operation, each untyped parameter with its locus.
type UntypedEntry = (String, UntypedKind, String, Vec<(String, String)>);

/// An operation's first untyped locus and its untyped parameters.
type UntypedOperation = (String, Vec<(String, String)>);

fn model_operation(
    operation: &OperationMemberRecord,
    records: &BTreeMap<&DeclarationKey, &DomainPackageRecord>,
    identities: &BTreeMap<DeclarationKey, EffectiveId>,
    meaning_handles: &BTreeMap<DeclarationKey, NodeKey>,
    variant_shapes: &BTreeMap<&DeclarationKey, EnumShape>,
    units: &BTreeMap<String, filament_exact::UnitId>,
    exact: Exact<'_>,
) -> Result<(OperationDeclaration, Option<UntypedOperation>), Unmapped> {
    let name =
        member_identity_name(&operation.owner.node, &operation.key.node).ok_or(Unmapped::Broken)?;
    // The first parameter or result of no checked type (FR-056-AC-43): the
    // operation is declared without it and refused where it is used.
    let mut untyped_locus: Option<String> = None;
    let mut untyped_parameters: Vec<(String, String)> = Vec::new();
    // A single `Clock`, directly or through aliases, is a place.
    let clock = |value_type: &ValueTypeRef, multiplicity: Multiplicity| {
        multiplicity.upper == Some(1)
            && multiplicity.lower == 1
            && matches!(
                crate::model::domain_package::unaliased(value_type, |key| records
                    .get(key)
                    .copied()),
                Some((ValueTypeRef::Clock, 0))
            )
    };
    let mut parameters = Vec::with_capacity(operation.parameters.len());
    let mut optional_parameters = Vec::with_capacity(operation.parameters.len());
    let mut clock_parameters = Vec::new();
    for (index, parameter) in operation.parameters.iter().enumerate() {
        let parameter_name = member_identity_name(&operation.key.node, &parameter.key.node)
            .ok_or(Unmapped::Broken)?;
        if clock(&parameter.value_type, parameter.multiplicity) {
            clock_parameters.push((index, parameter_name.to_owned()));
            continue;
        }
        let value_type = model_value_type(
            &parameter.value_type,
            parameter.multiplicity,
            records,
            identities,
            meaning_handles,
            variant_shapes,
            units,
            exact,
        )
        .map_err(|error| match error {
            Unmapped::QuantityName(_)
                if matches!(parameter.value_type, ValueTypeRef::Package(_)) =>
            {
                Unmapped::InDefinition
            }
            Unmapped::QuantityName(name) => Unmapped::QuantityType {
                name,
                member_identity: parameter.key.node.clone(),
                member_path: format!("Operation.params[{index}].typeRef"),
            },
            Unmapped::Untyped(_) => Unmapped::Untyped(format!("Operation.params[{index}].typeRef")),
            error => error,
        });
        let value_type = match value_type {
            Ok(value_type) => value_type,
            Err(Unmapped::Untyped(locus)) => {
                untyped_parameters.push((parameter_name.to_owned(), locus.clone()));
                untyped_locus.get_or_insert(locus);
                continue;
            }
            Err(error) => return Err(error),
        };
        let value_type = if parameter.presence == filament_exact::Presence::Optional {
            ValueType::option(value_type, exact.bounds(), exact.storage())?
        } else {
            value_type
        };
        optional_parameters.push(parameter.presence == filament_exact::Presence::Optional);
        parameters.push((parameter_name.to_owned(), value_type));
    }
    let clock_result = operation
        .result
        .as_ref()
        .is_some_and(|result| clock(&result.value_type, result.multiplicity));
    let result = operation
        .result
        .as_ref()
        .filter(|_| !clock_result)
        .map(|result| {
            model_value_type(
                &result.value_type,
                result.multiplicity,
                records,
                identities,
                meaning_handles,
                variant_shapes,
                units,
                exact,
            )
            .map_err(|error| match error {
                Unmapped::QuantityName(_)
                    if matches!(result.value_type, ValueTypeRef::Package(_)) =>
                {
                    Unmapped::InDefinition
                }
                Unmapped::QuantityName(name) => Unmapped::QuantityType {
                    name,
                    member_identity: operation.key.node.clone(),
                    member_path: "Operation.returns.typeRef".to_owned(),
                },
                Unmapped::Untyped(_) => Unmapped::Untyped("Operation.returns.typeRef".to_owned()),
                error => error,
            })
        })
        .transpose();
    let result = match result {
        Ok(result) => result,
        Err(Unmapped::Untyped(locus)) => {
            untyped_locus.get_or_insert(locus);
            None
        }
        Err(error) => return Err(error),
    };
    Ok((
        construct::operation_declaration_with_clocks(
            construct::operation_declaration_with_optional_parameters(
                construct::operation_declaration(
                    name,
                    parameters,
                    result,
                    operation.effect.clone(),
                ),
                &optional_parameters,
            ),
            clock_parameters,
            clock_result,
        ),
        untyped_locus.map(|locus| (locus, untyped_parameters)),
    ))
}

/// FR-103: each kept `requires`/`ensures` clause the driver parsed for
/// `model`'s operations, with its operation resolved in its owner's own
/// declarations. A clause naming no operation of the package, or one whose
/// owner is no object type, is a broken invariant of the driver's input.
fn operation_clause_declarations(
    alias: &str,
    model: &SelectedModel,
    table: &OperationTable,
    exact: Exact<'_>,
) -> Result<Vec<OperationClauseDeclaration>, AssemblyCause> {
    let package = model.view.domain_package();
    let identities = model.view.type_identities();
    model
        .operation_clauses
        .iter()
        .map(|clause| {
            let broken = || AssemblyCause::ModelType {
                alias: alias.to_owned(),
                node: clause.operation.node.clone(),
            };
            let operation = package
                .records
                .iter()
                .find_map(|record| match record {
                    DomainPackageRecord::OperationMember(operation)
                        if operation.key == clause.operation =>
                    {
                        Some(operation)
                    }
                    _ => None,
                })
                .ok_or_else(broken)?;
            let owner = identities.get(&operation.owner).ok_or_else(broken)?.clone();
            let name = member_identity_name(&operation.owner.node, &operation.key.node)
                .ok_or_else(broken)?;
            let declaration = table
                .declared_by(owner.clone())
                .iter()
                .find(|declared| declared.name() == name)
                .ok_or_else(broken)?;
            Ok(OperationClauseDeclaration {
                clause: clause.clone(),
                owner: operation.owner.clone(),
                context: owner.clone(),
                operation: construct::clause_operation(
                    owner,
                    declaration_copy::operation(declaration, exact.bounds(), exact.storage())
                        .map_err(AssemblyCause::Stopped)?,
                ),
            })
        })
        .collect()
}

/// FR-366: each type-level `Invariant` clause the driver parsed for `model`,
/// with its owner resolved: `self` is a composite value of a record value
/// type or an event type, and a reference to an object type, a state machine
/// or a process. A clause whose owner is none of these is a broken invariant
/// of the driver's input.
fn type_invariant_declarations(
    alias: &str,
    span: fsl_foundation::Span,
    model: &SelectedModel,
    handles: &BTreeMap<DeclarationKey, NodeKey>,
) -> Result<Vec<TypeInvariantDeclaration>, AssemblyCause> {
    let package = model.view.domain_package();
    let identities = model.view.type_identities();
    let roles = model.view.type_clause_roles();
    let slot = |key: &DeclarationKey| match (handles.get(key), identities.get(key)) {
        (Some(handle), _) => Some(TypeSlot::Composite(handle.clone())),
        (None, Some(identity)) => Some(TypeSlot::Object(identity.clone())),
        (None, None) => None,
    };
    model
        .type_invariants
        .iter()
        .map(|invariant| {
            let broken = || AssemblyCause::ModelType {
                alias: alias.to_owned(),
                node: invariant.clause.node.clone(),
            };
            let owner_is_typed = package.records.iter().any(|record| {
                record.key() == &invariant.owner
                    && matches!(
                        record,
                        DomainPackageRecord::RecordValueType(_)
                            | DomainPackageRecord::EventType(_)
                            | DomainPackageRecord::ObjectType(_)
                            | DomainPackageRecord::StateMachine(_)
                            | DomainPackageRecord::Process(_)
                            | DomainPackageRecord::PersistenceInterface(_)
                    )
            });
            let context = identities.get(&invariant.owner).ok_or_else(broken)?.clone();
            if !owner_is_typed {
                return Err(broken());
            }
            let self_type = match slot(&invariant.owner).ok_or_else(broken)? {
                TypeSlot::Composite(handle) => ValueType::Composite(handle),
                TypeSlot::Object(identity) => ValueType::Reference(identity),
            };
            let applies_to = roles
                .types()
                .filter(|(_, invariants)| invariants.contains(&invariant.clause))
                .filter_map(|(ty, _)| slot(ty))
                .collect();
            let is_guard = roles.role(&invariant.clause)
                == Some(crate::model::type_invariant::ClauseRole::Guard);
            Ok(TypeInvariantDeclaration {
                invariant: invariant.clone(),
                self_type,
                context,
                applies_to,
                span,
                is_guard,
                carried: !is_guard
                    && !package.records.iter().any(|record| {
                        record.key() == &invariant.owner
                            && matches!(record, DomainPackageRecord::PersistenceInterface(_))
                    }),
            })
        })
        .collect()
}

/// A function signature's type forms: its parameters' and its result's,
/// in source order.
fn signature_type_forms(function: &FunctionDeclaration) -> Vec<&TypeForm> {
    function
        .parameters
        .iter()
        .map(|(_, form)| form)
        .chain(std::iter::once(&function.result))
        .collect()
}

/// The type forms inside a function's `decreases` measure and body, in
/// source order: `convert<T>` and `allInstances<T>` targets, and the named
/// types of `fold<A>`, `reduce<A>`, `count<N>` and `sum<N>` as name forms
/// over the name's own span.
fn body_type_forms(function: &FunctionDeclaration) -> Vec<TypeForm> {
    expression_type_forms(
        [function.measure.as_ref(), Some(&function.body)]
            .into_iter()
            .flatten(),
    )
}

/// Every type form written inside `roots`, in source order.
fn expression_type_forms<'e>(roots: impl IntoIterator<Item = &'e Expression>) -> Vec<TypeForm> {
    let mut forms = Vec::new();
    for root in roots {
        let mut stack = vec![root.root()];
        while let Some(expression) = stack.pop() {
            match expression.node() {
                ExprNode::Convert { target, .. } | ExprNode::AllInstances { target, .. } => {
                    forms.push(target.clone());
                }
                ExprNode::Accumulate {
                    accumulator_type: name,
                    accumulator_type_span: span,
                    ..
                }
                | ExprNode::Count {
                    result_type: name,
                    result_type_span: span,
                    ..
                }
                | ExprNode::Sum {
                    result_type: Some(name),
                    result_type_span: Some(span),
                    ..
                } => forms.push(TypeForm::name(name.clone(), *span)),
                ExprNode::Boolean(_)
                | ExprNode::Absent
                | ExprNode::Null
                | ExprNode::Integer(_)
                | ExprNode::Float32(_)
                | ExprNode::Float64(_)
                | ExprNode::Rational(..)
                | ExprNode::DecimalValue { .. }
                | ExprNode::Quantity(_)
                | ExprNode::String(_)
                | ExprNode::ReferenceLiteral { .. }
                | ExprNode::Name(_)
                | ExprNode::Sum { .. }
                | ExprNode::Let { .. }
                | ExprNode::Case(_)
                | ExprNode::If { .. }
                | ExprNode::Binary { .. }
                | ExprNode::Negate(_)
                | ExprNode::Not(_)
                | ExprNode::Field { .. }
                | ExprNode::Present(_)
                | ExprNode::Value(_)
                | ExprNode::Deref(_)
                | ExprNode::Ref(_)
                | ExprNode::Select { .. }
                | ExprNode::Index { .. }
                | ExprNode::Call { .. }
                | ExprNode::Record { .. }
                | ExprNode::Collection { .. }
                | ExprNode::Map { .. }
                | ExprNode::Query { .. }
                | ExprNode::Population { .. }
                | ExprNode::Seq { .. }
                | ExprNode::Power { .. }
                | ExprNode::Flatten(_)
                | ExprNode::Size { .. }
                | ExprNode::Contains { .. }
                | ExprNode::DropFirst(_)
                | ExprNode::RemoveOne { .. }
                | ExprNode::Lookup { .. }
                | ExprNode::Dispatch { .. }
                | ExprNode::Pre(_)
                | ExprNode::SelfRef
                | ExprNode::Result
                | ExprNode::Reaches { .. }
                | ExprNode::Indexed { .. }
                | ExprNode::StepLabel { .. }
                | ExprNode::Stutter
                | ExprNode::ProtocolReference { .. } => {}
                // Not the S2 seam (`Typer::infer_form`'s own doc,
                // `fsl-semantics-check/src/check/check/typing.rs`): an
                // unconditional probe arm so this match keeps compiling
                // under `--cfg seam_probe`.
                #[cfg(seam_probe)]
                ExprNode::__SeamProbe => {}
            }
            // Children last-first, so the first child is visited next and
            // forms come out in source order.
            stack.extend(expression.children().into_iter().rev());
        }
    }
    forms
}

/// The declared-name check of one type form tree (FR-091 "The assembler
/// refuses"): every name must bind exactly one declaration of the unit or
/// one object, record or event type of an admitted domain package. A
/// `Reference<Q>` target must name an object type, and a floating type's
/// rounding mode must be spellable (FR-091-OQ-4: floating types are admitted).
#[implements("FR-091-AC-79")]
#[allow(clippy::too_many_arguments)]
fn check_names(
    exact: Exact<'_>,
    unit: &Unit,
    names: &Names,
    spellings: &ModelSpellings,
    source: Option<&RawSourceRef>,
    imports: &BTreeMap<String, AdmittedImport>,
    form: &TypeForm,
    errors: &mut Vec<AssemblyError>,
) {
    let mut stack = vec![form];
    while let Some(form) = stack.pop() {
        match &form.head {
            // FR-091-OQ-4: a floating type carries its rounding mode and is
            // admitted; only an unspellable mode is refused.
            TypeFormHead::Builtin(BuiltinType::Float32 | BuiltinType::Float64) => {
                if let Some(spelled) = form.bounds.first() {
                    if parse_rounding_mode(spelled).is_none() {
                        errors.push(AssemblyError {
                            cause: AssemblyCause::IllFormedBounds(TypeFormFault::Malformed),
                            span: form.span,
                        });
                    }
                }
            }
            TypeFormHead::Builtin(BuiltinType::Clock) => errors.push(AssemblyError {
                cause: AssemblyCause::TimedNotChecked(TimedConstruct::Clock),
                span: form.span,
            }),
            // FSpec FR-144-AC-33: the unbounded package `Rational` has no
            // canonical-key row, so it is no map key; it is refused at the key
            // type rather than as a name with no checked type.
            TypeFormHead::Builtin(BuiltinType::Map) => {
                for (index, argument) in form.arguments.iter().enumerate() {
                    match &argument.head {
                        TypeFormHead::Name(name)
                            if index == 0 && spellings.unbounded_rational(source, &name.name) =>
                        {
                            errors.push(AssemblyError {
                                cause: AssemblyCause::IllFormedBounds(
                                    TypeFormFault::IneligibleMapKey,
                                ),
                                span: argument.span,
                            });
                        }
                        _ => stack.push(argument),
                    }
                }
            }
            TypeFormHead::Builtin(BuiltinType::Quantity) => {
                if let Some(target) = form.arguments.first() {
                    let scope = names.in_unit(spellings, source, exact);
                    if let Err(error) = super::type_form::quantity_unit(&scope, target) {
                        errors.push(resolution_error(unit, error));
                    }
                }
            }
            TypeFormHead::Builtin(BuiltinType::Reference) => {
                for target in &form.arguments {
                    // `Reference<Clock>` is the checked clock-place handle
                    // type. Clock is a native temporal value, not an object
                    // declaration that must resolve through the model's
                    // package spellings.
                    if super::type_form::is_clock_type_form(target) {
                        continue;
                    }
                    let name = match &target.head {
                        TypeFormHead::Name(name) => name,
                        TypeFormHead::Builtin(_)
                        | TypeFormHead::Collection(_)
                        | TypeFormHead::Population
                        | TypeFormHead::UnitExpression(_) => continue,
                    };
                    if spellings.object_type(source, &name.name).is_none() {
                        errors.push(AssemblyError {
                            cause: AssemblyCause::UnresolvedTypeName {
                                name: name.name.clone(),
                            },
                            span: target.span,
                        });
                    }
                }
            }
            TypeFormHead::Name(name) => match unit.declared.get(&name.name).map(Vec::len) {
                // FSpec FR-828: a reserved step identity type is admitted only as a
                // temporal clause's capture type, which this walk does not visit.
                _ if super::step_read::identity_named(&name.name).is_some() => {
                    errors.push(AssemblyError {
                        cause: AssemblyCause::IllFormedBounds(
                            TypeFormFault::StepIdentityOutsideCapture,
                        ),
                        span: form.span,
                    });
                }
                // FR-091: a native spelling is a candidate beside the unit's
                // own forms, so it resolves only when the unit declares none.
                None | Some(0) if is_native_scalar_name(&name.name) => {}
                None | Some(0) if spellings.declares(source, &name.name) => {}
                None | Some(0)
                    if name
                        .segments
                        .first()
                        .is_some_and(|qualifier| imports.contains_key(qualifier)) =>
                {
                    errors.push(AssemblyError {
                        cause: AssemblyCause::ImportedTypeName {
                            name: name.name.clone(),
                        },
                        span: form.span,
                    });
                }
                None | Some(0) => errors.push(AssemblyError {
                    cause: AssemblyCause::UnresolvedTypeName {
                        name: name.name.clone(),
                    },
                    span: form.span,
                }),
                Some(1) if !is_native_scalar_name(&name.name) => {}
                Some(_) => errors.push(AssemblyError {
                    cause: AssemblyCause::AmbiguousTypeName {
                        name: name.name.clone(),
                        candidates: unit.candidates(&name.name),
                        native: is_native_scalar_name(&name.name),
                    },
                    span: form.span,
                }),
            },
            TypeFormHead::Builtin(
                BuiltinType::Boolean
                | BuiltinType::Integer
                | BuiltinType::Int
                | BuiltinType::Rational
                | BuiltinType::Decimal
                | BuiltinType::Text
                | BuiltinType::Option,
            )
            | TypeFormHead::Collection(_)
            | TypeFormHead::Population
            | TypeFormHead::UnitExpression(_) => stack.extend(&form.arguments),
        }
    }
}

/// The aliases one type form names, by index into the unit's aliases.
fn named_aliases(unit: &Unit, form: &TypeForm) -> Vec<usize> {
    let mut named = Vec::new();
    let mut stack = vec![form];
    while let Some(form) = stack.pop() {
        if let TypeFormHead::Name(name) = &form.head {
            if let Some([(Declared::Alias(index), _)]) =
                unit.declared.get(&name.name).map(Vec::as_slice)
            {
                named.push(*index);
            }
        }
        stack.extend(&form.arguments);
    }
    named
}

/// A resolution error as an assembler error.
#[implements("FR-091-AC-44")]
#[implements("FR-091-AC-79")]
fn resolution_error(unit: &Unit, error: TypeFormError) -> AssemblyError {
    let cause = match error.fault {
        TypeFormFault::MissingName(name) => AssemblyCause::UnresolvedTypeName { name },
        TypeFormFault::MissingQualifiedName(name) => {
            AssemblyCause::UnresolvedTypeName { name: name.name }
        }
        TypeFormFault::UnresolvedUnitName { name, packages } => {
            AssemblyCause::UnresolvedUnitName { name, packages }
        }
        TypeFormFault::AmbiguousUnitName { name, candidates } => AssemblyCause::AmbiguousTypeName {
            name,
            candidates,
            native: false,
        },
        TypeFormFault::AmbiguousName(name) => AssemblyCause::AmbiguousTypeName {
            candidates: unit.candidates(&name),
            native: is_native_scalar_name(&name),
            name,
        },
        fault @ (TypeFormFault::Malformed
        | TypeFormFault::EmptyInterval
        | TypeFormFault::IntegerOutsideI128(_)
        | TypeFormFault::DenominatorBelowOne
        | TypeFormFault::MalformedDecimal
        | TypeFormFault::EmptyTextBounds
        | TypeFormFault::EmptyCardinality
        | TypeFormFault::UnitArithmetic(_)
        | TypeFormFault::IneligibleMapKey
        | TypeFormFault::StepIdentityOutsideCapture) => AssemblyCause::IllFormedBounds(fault),
        TypeFormFault::UnitIdentity(cause) => {
            AssemblyCause::handle(NodeKeyRefusal::Identity(cause))
        }
        TypeFormFault::ClockNotChecked => AssemblyCause::TimedNotChecked(TimedConstruct::Clock),
        TypeFormFault::Stopped(stop) => AssemblyCause::Stopped(stop),
    };
    AssemblyError {
        cause,
        span: error.span,
    }
}

/// Re-resolves source object members after the unit's complete type
/// namespace has been assembled. The synthetic domain package is needed
/// earlier for structural model checks, before these names are available;
/// its member types are temporary placeholders only.
struct SourceObjectTypeContext<'a> {
    unit: &'a Unit,
    names: &'a Names,
    spellings: &'a ModelSpellings,
    source_owners: &'a BTreeMap<String, RawSourceRef>,
    object_sources: &'a [Option<RawSourceRef>],
    authoring: Option<&'a super::AuthoringObservation>,
    exact: Exact<'a>,
}

#[implements("FR-096-AC-1", "FR-569-AC-6", "FSpec-FR-450-AC-8")]
fn resolve_source_object_members(
    context: SourceObjectTypeContext<'_>,
    models: &mut [SelectedModel],
    object_types: &mut [ObjectTypeDeclaration],
    operations: &mut OperationTable,
    errors: &mut Vec<AssemblyError>,
) -> BTreeMap<DeclarationKey, (Span, Option<RawSourceRef>)> {
    let SourceObjectTypeContext {
        unit,
        names,
        spellings,
        source_owners,
        object_sources,
        authoring,
        exact,
    } = context;
    let mut normalized_fields = BTreeMap::new();
    let mut normalized_operations = BTreeMap::new();
    let mut operation_spans = BTreeMap::new();
    let reference_models = models
        .iter()
        .filter(|model| !model.alias.is_empty())
        .map(|model| model.view.shared_model_index().clone())
        .collect::<Vec<_>>();
    for (object_index, object) in unit.objects.iter().enumerate() {
        let Some(index) = object_types
            .iter()
            .position(|declaration| declaration.name() == object.name.name)
        else {
            continue;
        };
        let declaration = &object_types[index];
        let key = declaration.key();
        let authoring = authoring.filter(|query| {
            object_sources
                .get(object_index)
                .and_then(Option::as_ref)
                .is_none_or(|source| source == query.source().reference())
        });
        if let Some(query) = authoring {
            query.definition_with(object.name.span, || {
                super::authoring::Target::ModelObject(key.clone())
            });
        }
        let object_name = declaration.name().to_owned();
        let supertypes = declaration.supertypes().to_vec();
        let owner_key = models.iter().find_map(|model| {
            if !model.alias.is_empty() {
                return None;
            }
            model
                .view
                .domain_package()
                .records
                .iter()
                .find_map(|record| {
                    let DomainPackageRecord::ObjectType(object_type) = record else {
                        return None;
                    };
                    (type_identity_segment(&object_type.key.package, &object_type.key.node)
                        == Some(object.name.name.as_str()))
                    .then(|| object_type.key.clone())
                })
        });
        let object_names = names
            .in_unit(spellings, source_owners.get(&object.name.name), exact)
            .with_authoring(authoring, unit);
        let mut fields = Vec::new();
        for member in &object.members {
            let ObjectMemberForm::Field(field) = member else {
                continue;
            };
            let Some(existing) = declaration
                .attributes()
                .iter()
                .find(|existing| existing.name() == field.name.name)
            else {
                // Clock places are carried by the timed model rather than
                // the value type environment.
                continue;
            };
            let resolved = resolve_form(&object_names, &field.type_form);
            object_names.settle_type_site();
            match resolved {
                Ok(value_type) => {
                    if let Some(query) = authoring {
                        query.definition_with(field.name.span, || {
                            super::authoring::Target::ModelField(
                                filament_semantic_value::declaration::FieldRef {
                                    owner: key.clone(),
                                    name: field.name.name.clone(),
                                },
                            )
                        });
                    }
                    let normalized = match owner_key
                        .as_ref()
                        .map(|_| source_member_type(&value_type, exact))
                        .transpose()
                    {
                        Ok(normalized) => normalized,
                        Err(stop) => {
                            errors.push(AssemblyError {
                                cause: AssemblyCause::Stopped(stop),
                                span: field.name.span,
                            });
                            return operation_spans;
                        }
                    };
                    let resolved = FieldDeclaration::new(
                        field.name.name.clone(),
                        value_type,
                        if field.optional {
                            Presence::Optional
                        } else {
                            Presence::Required
                        },
                    );
                    fields.push(match existing.redefines() {
                        Some(target) => resolved.with_redefines(target.clone()),
                        None => resolved,
                    });
                    if let (Some(owner), Some(normalized)) = (&owner_key, normalized) {
                        normalized_fields.insert(
                            source_member_declaration_key(owner, &field.name.name),
                            normalized,
                        );
                    }
                }
                Err(error) => errors.push(resolution_error(unit, error)),
            }
        }
        object_types[index] = ObjectTypeDeclaration::new(key.clone(), object_name, fields)
            .with_supertypes(supertypes);

        let existing_operations = operations.declared_by(key.clone());
        let mut resolved_operations = Vec::new();
        for member in &object.members {
            let ObjectMemberForm::Operation(operation) = member else {
                continue;
            };
            let mut parameters = Vec::new();
            let mut clocks = Vec::new();
            let mut normalized_parameters = Vec::new();
            for (position, parameter) in operation.parameters.iter().enumerate() {
                if matches!(
                    &parameter.value_type.head,
                    TypeFormHead::Builtin(BuiltinType::Clock)
                ) {
                    clocks.push((position, parameter.name.name.clone()));
                    normalized_parameters.push((ValueTypeRef::Clock, Multiplicity::one()));
                    continue;
                }
                let resolved = resolve_form(&object_names, &parameter.value_type);
                object_names.settle_type_site();
                match resolved {
                    Ok(value_type) => {
                        if let Some(query) = authoring {
                            query.operation_parameter(
                                &key,
                                &operation.name.name,
                                parameters.len(),
                                parameter.name.span,
                            );
                        }
                        match source_member_type(&value_type, exact) {
                            Ok(normalized) => normalized_parameters.push(normalized),
                            Err(stop) => {
                                errors.push(AssemblyError {
                                    cause: AssemblyCause::Stopped(stop),
                                    span: parameter.name.span,
                                });
                                return operation_spans;
                            }
                        }
                        parameters.push((parameter.name.name.clone(), value_type));
                    }
                    Err(error) => errors.push(resolution_error(unit, error)),
                }
            }
            let (result, clock_result) = match &operation.result {
                Some(form) if matches!(&form.head, TypeFormHead::Builtin(BuiltinType::Clock)) => {
                    (None, true)
                }
                Some(form) => match resolve_form(&object_names, form) {
                    Ok(value_type) => (Some(value_type), false),
                    Err(error) => {
                        errors.push(resolution_error(unit, error));
                        (None, false)
                    }
                },
                None => (None, false),
            };
            if let Some(owner) = &owner_key {
                let normalized_result = match &operation.result {
                    Some(form)
                        if matches!(&form.head, TypeFormHead::Builtin(BuiltinType::Clock)) =>
                    {
                        Some((ValueTypeRef::Clock, Multiplicity::one()))
                    }
                    Some(_) => match result
                        .as_ref()
                        .map(|value_type| source_member_type(value_type, exact))
                        .transpose()
                    {
                        Ok(normalized) => normalized,
                        Err(stop) => {
                            errors.push(AssemblyError {
                                cause: AssemblyCause::Stopped(stop),
                                span: operation.name.span,
                            });
                            return operation_spans;
                        }
                    },
                    None => None,
                };
                let member = source_member_declaration_key(owner, &operation.name.name);
                operation_spans.insert(
                    member.clone(),
                    (
                        operation.span,
                        object_sources.get(object_index).cloned().flatten(),
                    ),
                );
                normalized_operations.insert(member, (normalized_parameters, normalized_result));
            }
            let effect = existing_operations
                .iter()
                .find(|existing| existing.name() == operation.name.name)
                .map(|existing| existing.effect().clone())
                .unwrap_or_default();
            if let Some(query) = authoring {
                query.definition_with(operation.name.span, || {
                    super::authoring::Target::ModelOperation(
                        key.clone(),
                        operation.name.name.clone(),
                    )
                });
            }
            resolved_operations.push(construct::operation_declaration_with_clocks(
                construct::operation_declaration(
                    operation.name.name.clone(),
                    parameters,
                    result,
                    effect,
                ),
                clocks,
                clock_result,
            ));
        }
        if !resolved_operations.is_empty() {
            construct::declare_operations(operations, key, resolved_operations);
        }
    }
    let source_spellings: Result<
        BTreeMap<String, Arc<crate::model::spelling::SourceSpellings>>,
        Stop,
    > = models
        .iter()
        .filter(|model| model.alias.is_empty())
        .map(|model| {
            Ok((
                model.view.domain_package().model_selection.identity.clone(),
                Arc::new(source_spellings::build(
                    unit,
                    names,
                    spellings,
                    source_owners,
                    model,
                    models,
                    exact,
                )?),
            ))
        })
        .collect();
    let source_spellings = match source_spellings {
        Ok(source_spellings) => source_spellings,
        Err(stop) => {
            let span = unit
                .objects
                .first()
                .map_or(Span { start: 0, end: 0 }, |object| object.name.span);
            errors.push(AssemblyError {
                cause: AssemblyCause::Stopped(stop),
                span,
            });
            return operation_spans;
        }
    };
    for model in models.iter_mut().filter(|model| model.alias.is_empty()) {
        model.view = model.view.with_resolved_source_member_types(
            &normalized_fields,
            &normalized_operations,
            reference_models.clone(),
            source_spellings
                .get(&model.view.domain_package().model_selection.identity)
                .cloned()
                .unwrap_or_default(),
        );
    }
    operation_spans
}

/// A source member separates exactly one outer collection into multiplicity.
#[implements("FR-569-AC-15")]
pub(super) fn source_member_type(
    value_type: &ValueType,
    exact: Exact<'_>,
) -> Result<(ValueTypeRef, Multiplicity), Stop> {
    let (element, multiplicity) = match value_type {
        ValueType::Collection(collection) => {
            let (ordered, unique) = match collection.kind() {
                CollectionKind::Set => (false, true),
                CollectionKind::Bag => (false, false),
                CollectionKind::Sequence => (true, false),
                CollectionKind::OrderedSet => (true, true),
            };
            let (lower, upper) = collection
                .bound()
                .map_or((0, None), |bound| (bound.minimum(), Some(bound.maximum())));
            (
                collection.element(),
                Multiplicity {
                    lower,
                    upper,
                    ordered,
                    unique,
                },
            )
        }
        _ => (value_type, Multiplicity::one()),
    };
    let value_ref = match element {
        ValueType::Reference(identity) => ValueTypeRef::Package(DeclarationKey {
            package: identity.original().package().to_owned(),
            node: identity.original().node().to_owned(),
        }),
        _ => ValueTypeRef::Resolved(
            exact.retain(element.checked_copy(exact.bounds(), exact.storage())?)?,
        ),
    };
    Ok((value_ref, multiplicity))
}

fn source_member_declaration_key(owner: &DeclarationKey, name: &str) -> DeclarationKey {
    DeclarationKey {
        package: owner.package.clone(),
        node: format!("{}/{name}", owner.node),
    }
}

/// The admitted enum of `form` under `owners` (FR-091 "Enum declarations"
/// steps 2 to 5). The cases are sorted by byte order unless the form is
/// `ordered`. A refusal here is a nominal-admission fault: the caller has
/// already refused a repeated case.
fn admit_enum(
    form: &EnumForm,
    owner: &SourceOwner,
    package_name: &str,
    owners: &OwnerSelection,
    exact: Exact<'_>,
) -> Result<EnumBinding, NominalRefusal> {
    let (bounds, storage) = (exact.bounds(), exact.storage());
    let mut cases: Vec<String> = form
        .members
        .iter()
        .map(|member| member.case.name.clone())
        .collect();
    if !form.ordered {
        cases.sort();
    }
    let preimage = EnumDeclarationPreimage::new(
        owner.node_owner(package_name),
        vec![form.name.name.clone()],
        form.ordered,
        cases.clone(),
        bounds,
        storage,
    )?;
    let key = preimage.key(bounds, storage)?;
    let declaration = AdmittedEnumDeclaration::admit(preimage, key, owners, bounds, storage)?;
    let mut members = Vec::with_capacity(cases.len());
    for case in cases {
        let member = EnumMemberPreimage::new(declaration.key(), case, bounds, storage)?;
        let member_key = member.key(bounds, storage)?;
        members.push(declaration.admit_member(&member, member_key, bounds, storage)?);
    }
    Ok(EnumBinding::new(
        form.name.name.clone(),
        declaration,
        members,
        bounds,
        storage,
    )?)
}

/// Values stage 0 hands to the later stages.
struct AssemblyStage0<'a> {
    source: RawSourceRef,
    sources: Vec<RawSourceRef>,
    source_owners: BTreeMap<String, RawSourceRef>,
    source_order: Vec<SourceOwner>,
    authoring: Option<super::AuthoringObservation>,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    execution_points: BTreeMap<String, crate::value::member::AcceptedPoint>,
    model_selection_units: Vec<usize>,
    repeated_model_selection_units: Vec<(usize, usize)>,
    import_selection_units: Vec<usize>,
    errors: Vec<AssemblyError>,
    selections: SourceSelections,
    models: Vec<SelectedModel>,
    model_versions: BTreeMap<String, String>,
    model_meter: NormalizationSteps,
    rows: crate::model::intake::SelectedExactRows,
    record_clauses: BTreeMap<String, DeclarationKey>,
    unit: Unit,
    owner: SourceOwner,
    source_node_owners: BTreeMap<String, SourceOwner>,
    quantity_owners: OwnerSelection,
    domain_selections: usize,
    source_object_identity_fields: BTreeMap<DeclarationKey, Vec<String>>,
    package_name: String,
    imports: Vec<AdmittedImport>,
    limits: AssemblyLimits,
}

/// The result of assembling the unit's dimensions and units.
type QuantityResult = Result<Assembled, units::Refused>;

/// Values stage 1 hands to the later stages.
struct AssemblyStage1 {
    admitted: Vec<AdmittedModel>,
    object_types: Vec<ObjectTypeDeclaration>,
    model_composites: Vec<CompositeDeclaration>,
    model_variant_types: Vec<VariantTypeDeclaration>,
    model_scalars: Vec<(String, filament_exact::ValueType)>,
    model_aliases: Vec<(String, TypeArgumentAlias)>,
    model_records: ModelRecords,
    model_relationships: Vec<RelationshipDeclaration>,
    model_untyped_members: Vec<UntypedMember>,
    operations: OperationTable,
    object_spans: BTreeMap<String, Span>,
    operation_clauses: Vec<OperationClauseDeclaration>,
    type_invariants: Vec<TypeInvariantDeclaration>,
    model_spellings: ModelSpellings,
    package_unit_ids: Vec<UnitId>,
    qualified: BTreeMap<String, AdmittedImport>,
    function_selections: BTreeMap<usize, AuthoredProfileSelection>,
}

/// Values stage 2 hands to the later stages.
struct AssemblyStage2 {
    quantities: Option<Assembled>,
    equivalences: Vec<equivalence::DimensionEquivalence>,
    names: Names,
    enums: Vec<EnumBinding>,
    handles: Vec<NodeKey>,
}

/// Values stage 3 hands to the later stages.
struct AssemblyStage3 {
    resolved: Vec<Option<ValueType>>,
    source_operation_spans: BTreeMap<DeclarationKey, (Span, Option<RawSourceRef>)>,
    declarations: Vec<CompositeDeclaration>,
    declared_type_spans: BTreeMap<String, Span>,
    signatures: Vec<(
        Vec<(String, filament_exact::ValueType)>,
        filament_exact::ValueType,
    )>,
    type_spans: BTreeMap<String, Span>,
}

/// Values stage 4 hands to the later stages.
struct AssemblyStage4 {
    types: TypeEnvironment,
    staged: Option<super::check::StagedTypes>,
    admitted: Vec<AdmittedModel>,
    operation_references: Vec<(usize, Span)>,
    state_clauses: Vec<StateClauseDeclaration>,
    state_graph_claims: Vec<StateGraphDeclaration>,
    protocol_attempts: Vec<Vec<AttemptDeclaration>>,
    terminals: Vec<TerminalClauseDeclaration>,
    refinements: Vec<RefinementDeclaration>,
    operation_bodies: Vec<OperationBodyDeclaration>,
    operation_body_sources: BTreeMap<DeclarationKey, RawSourceRef>,
    hybrids: Vec<HybridDeclaration>,
    hybrid_claims: Vec<HybridClaimDeclaration>,
    selected_views: BTreeMap<String, EffectiveView>,
}

/// The names of the unit's predicate declarations.
fn predicate_names(functions: &[FunctionDeclaration]) -> BTreeSet<&str> {
    functions
        .iter()
        .filter(|function| function.kind() == fsl_forms::DeclarationKind::Predicate)
        .map(|function| function.name.as_str())
        .collect()
}

fn refuse<T>(errors: Vec<AssemblyError>) -> Result<T, AssemblyRefusal> {
    Err(AssemblyRefusal::from_errors(errors))
}

/// The unit's records and tuples as one admitted declaration set (FR-143),
/// or every refusal: each refused declaration is set aside and the rest
/// admitted again, so one declaration's refusal does not hide another's.
/// A declaration refused only because it names one set aside
/// (`UnknownDeclaration`) is a consequence, not an error of its own, and is
/// not reported. Each round sets aside at least one declaration, so this
/// ends.
fn admit_types(
    declarations: Vec<CompositeDeclaration>,
    object_types: &[ObjectTypeDeclaration],
    spans: &BTreeMap<String, Span>,
    environment: TypeEnvironmentLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedTypes, AssemblyRefusal> {
    admit_types_with(
        declarations,
        object_types,
        spans,
        environment,
        bounds,
        storage,
        |declarations, object_types, environment, bounds, storage| {
            // The environment the clause typer reads. A redefinition the
            // model's conformance stage must judge (a widened type) is not
            // this admission's refusal, so the widening field is typed as the
            // declaration it is and the staged admission keeps the
            // redefinition for the stage and for `complete`.
            let mut typed = declaration_copy::objects(object_types, bounds, storage)?;
            // `Reference<Clock>` is the checker's synthetic clock-place
            // handle. TypeEnvironment admits references only to an object
            // declaration, so provide its canonical native target only to
            // type admission and staging. Checked lowering collapses this
            // exact target to the `clock_reference` scalar node, and the
            // typer excludes it from model-object receiver routing.
            let clock_reference_target =
                crate::model::clock_reference::clock_reference_target(bounds, storage)?;
            if !typed
                .iter()
                .any(|object_type| object_type.key() == clock_reference_target.clone())
            {
                typed.push(ObjectTypeDeclaration::new(
                    clock_reference_target.clone(),
                    "ClockReference",
                    Vec::new(),
                ));
            }
            declare_cardinality_narrowing(&mut typed, bounds, storage)?;
            let mut rounds = typed.iter().map(|ty| ty.attributes().len()).sum::<usize>() + 1;
            let types = loop {
                match TypeEnvironment::bounded(
                    declaration_copy::composites(declarations, bounds, storage)?,
                    declaration_copy::objects(&typed, bounds, storage)?,
                    environment,
                    bounds,
                    storage,
                ) {
                    Err(EnvironmentError::Failure(EnvironmentFailure::Refused(invalid))) => {
                        let DeclarationCause::RedefinitionWidens(widened) = &invalid.cause else {
                            return Err(EnvironmentFailure::Refused(invalid).into());
                        };
                        rounds -= 1;
                        if rounds == 0
                            || !relax_widening(
                                &mut typed,
                                &invalid.declaration,
                                widened,
                                bounds,
                                storage,
                            )?
                        {
                            return Err(EnvironmentFailure::Refused(invalid).into());
                        }
                    }
                    other => break other?,
                }
            };
            let staged = if object_types.is_empty() {
                None
            } else {
                let mut staged = declaration_copy::objects(object_types, bounds, storage)?;
                if !staged
                    .iter()
                    .any(|object_type| object_type.key() == clock_reference_target.clone())
                {
                    staged.push(ObjectTypeDeclaration::new(
                        clock_reference_target,
                        "ClockReference",
                        Vec::new(),
                    ));
                }
                declare_cardinality_narrowing(&mut staged, bounds, storage)?;
                Some(super::check::StagedTypes::new(
                    declaration_copy::composites(declarations, bounds, storage)?,
                    staged,
                    environment,
                ))
            };
            Ok(AdmittedTypes { types, staged })
        },
    )
}

/// The environment unit assembly admits for the one `model` declaration
/// `alias` over `view`: the same object-type declarations and admission as
/// [`AssemblyRun`]'s, under the default environment limits.
#[cfg(any(test, feature = "test-support"))]
pub fn model_type_environment(
    alias: &str,
    view: &crate::model::normalize::EffectiveView,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<TypeEnvironment, AssemblyRefusal> {
    let span = Span { start: 0, end: 0 };
    let model = crate::model::intake::SelectedModel {
        alias: alias.to_owned(),
        span,
        view: view.clone(),
        operation_clauses: Vec::new(),
        type_invariants: Vec::new(),
    };
    let types = model_object_types(
        alias,
        &model,
        span,
        &mut OperationTable::default(),
        &BTreeMap::new(),
        &[],
        Exact::new(bounds, storage),
    )
    .map_err(AssemblyRefusal::from_errors)?;
    let spans = types
        .objects
        .iter()
        .map(|declaration| (declaration.name().to_owned(), span))
        .collect();
    admit_types(
        types.composites,
        &types.objects,
        &spans,
        TypeEnvironmentLimits::default(),
        bounds,
        storage,
    )
    .map(|admitted| admitted.types)
}

/// FR-940: the operations S3's assembly declares for the selected domain
/// packages `views` (FR-120 "Operations"), each typed as assembly types it
/// with `units` the unit names its types may name (FR-505). The package
/// route reads the operation table of a package's model selections through
/// this function, so it and the source route build one table.
///
/// # Errors
///
/// [`AssemblyRefusal`] with assembly's errors for a view whose operations
/// assembly does not type.
pub fn model_operation_table<'v>(
    views: impl IntoIterator<Item = &'v crate::model::normalize::EffectiveView>,
    units: &BTreeMap<String, filament_exact::UnitId>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<OperationTable, AssemblyRefusal> {
    let span = Span { start: 0, end: 0 };
    let mut table = OperationTable::default();
    for view in views {
        // A domain package's alias is the package's spelling in source,
        // which only names its declarations; it does not enter the table.
        let alias = view.domain_package().model_selection.identity.clone();
        let model = crate::model::intake::SelectedModel {
            alias: alias.clone(),
            span,
            view: view.clone(),
            operation_clauses: Vec::new(),
            type_invariants: Vec::new(),
        };
        model_object_types(
            &alias,
            &model,
            span,
            &mut table,
            units,
            &[],
            Exact::new(bounds, storage),
        )
        .map_err(AssemblyRefusal::from_errors)?;
    }
    Ok(table)
}

/// Assemble the data declarations of an already normalized selected model.
/// The caller supplies the authenticated declaration span and retains its
/// existing unit environment; this does not normalize the model again.
fn verified_union_matches_resolved(held: &CompositeShape, declared: &CompositeShape) -> bool {
    let (CompositeShape::Union(held), CompositeShape::Union(declared)) = (held, declared) else {
        return false;
    };
    held.len() == declared.len()
        && held.iter().zip(declared).all(|(held, declared)| {
            held.member().is_some()
                && declared.member().is_none()
                && held.identifier() == declared.identifier()
                && held.positions() == declared.positions()
        })
}

/// The refusal of an assembly step the bounded kernel stopped.
fn stopped(span: Span, stop: Stop) -> AssemblyRefusal {
    AssemblyRefusal::one(AssemblyError {
        span,
        cause: AssemblyCause::Stopped(stop),
    })
}

mod union_environment;
pub use union_environment::admit_with_original_union_keys;
use union_environment::readmit_package_environment;

#[implements("FR-056-AC-43", "FR-940-AC-29", "FR-940-AC-67", "FR-940-AC-78")]
pub(crate) fn dense_model_data_environment(
    view: &crate::model::normalize::EffectiveView,
    span: Span,
    existing: &TypeEnvironment,
    units: &BTreeMap<String, filament_exact::UnitId>,
    limits: TypeEnvironmentLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<TypeEnvironment, AssemblyRefusal> {
    let alias = view.domain_package().model_selection.identity.clone();
    let selected = SelectedModel {
        alias: alias.clone(),
        span,
        view: view.clone(),
        operation_clauses: Vec::new(),
        type_invariants: Vec::new(),
    };
    let declared = model_object_types(
        &alias,
        &selected,
        span,
        &mut OperationTable::default(),
        units,
        &[],
        Exact::new(bounds, storage),
    )
    .map_err(AssemblyRefusal::from_errors)?;
    let unread = |node: String| {
        AssemblyRefusal::one(AssemblyError {
            span,
            cause: AssemblyCause::UnsupportedModelMember {
                alias: alias.clone(),
                node,
            },
        })
    };
    let mut composites = BTreeMap::new();
    for declaration in existing.composites() {
        composites.insert(
            declaration.key(),
            declaration_copy::composite(declaration, bounds, storage)
                .map_err(|stop| stopped(span, stop))?,
        );
    }
    let mut objects = BTreeMap::new();
    for declaration in existing.object_types() {
        objects.insert(
            declaration.key(),
            declaration_copy::object(declaration, bounds, storage)
                .map_err(|stop| stopped(span, stop))?,
        );
    }
    for declaration in declared.composites {
        if let Some(held) = composites.get(&declaration.key()) {
            if held.shape() != declaration.shape() {
                if verified_union_matches_resolved(held.shape(), declaration.shape()) {
                    // Dense-model assembly carries the same union topology
                    // with resolved names. Retain the admitted package
                    // declaration, whose verified members are required to
                    // construct runtime union values.
                    continue;
                }
                return Err(unread(declaration.name().to_owned()));
            }
        }
        composites.insert(declaration.key(), declaration);
    }
    for declaration in declared.objects {
        if objects.get(&declaration.key()).is_some_and(|held| {
            held.attributes() != declaration.attributes()
                || held.supertypes() != declaration.supertypes()
        }) {
            return Err(unread(declaration.name().to_owned()));
        }
        objects.insert(declaration.key(), declaration);
    }
    let spans = composites
        .values()
        .map(|declaration| declaration.name())
        .chain(objects.values().map(|declaration| declaration.name()))
        .map(|name| (name.to_owned(), span))
        .collect();
    readmit_package_environment(
        composites, objects, &spans, limits, bounds, storage, existing,
    )
}

/// `existing` extended with the selected native object data types of the
/// already normalized `view`, declared as S3's assembly declares them (their
/// own and inherited fields, owner-linked, no second normalization). Contract
/// IR's selected type projection can omit data when sidecar facts are absent.
/// Every other declaration of `existing` is kept, and a declaration already
/// present must agree with the native model.
///
/// Admission runs under the caller's `limits`, `bounds` and `storage`; this function
/// grants no allowance of its own.
///
/// # Errors
///
/// [`AssemblyRefusal`] when selected declarations disagree with the held
/// environment or the extended declarations are not an admitted environment.
/// Members with no checked type remain in the retained model view and are
/// refused only where a clause or input supplies them.
#[implements("FR-056-AC-43", "FR-940-AC-66", "FR-940-AC-77")]
#[allow(clippy::too_many_arguments)]
pub(crate) fn state_object_environment(
    view: &crate::model::normalize::EffectiveView,
    span: Span,
    existing: &TypeEnvironment,
    selected_objects: &BTreeSet<filament_exact::EffectiveId>,
    units: &BTreeMap<String, filament_exact::UnitId>,
    limits: TypeEnvironmentLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<TypeEnvironment, AssemblyRefusal> {
    let alias = view.domain_package().model_selection.identity.clone();
    let selected = SelectedModel {
        alias: alias.clone(),
        span,
        view: view.clone(),
        operation_clauses: Vec::new(),
        type_invariants: Vec::new(),
    };
    let declared = model_object_types(
        &alias,
        &selected,
        span,
        &mut OperationTable::default(),
        units,
        &[],
        Exact::new(bounds, storage),
    )
    .map_err(AssemblyRefusal::from_errors)?;
    let unread = |node: String| {
        AssemblyRefusal::one(AssemblyError {
            span,
            cause: AssemblyCause::UnsupportedModelMember {
                alias: alias.clone(),
                node,
            },
        })
    };
    let mut objects = BTreeMap::new();
    for declaration in existing.object_types() {
        objects.insert(
            declaration.key(),
            declaration_copy::object(declaration, bounds, storage)
                .map_err(|stop| stopped(span, stop))?,
        );
    }
    for declaration in declared
        .objects
        .into_iter()
        .filter(|declaration| selected_objects.contains(&declaration.key()))
    {
        if objects.get(&declaration.key()).is_some_and(|held| {
            held.attributes() != declaration.attributes()
                || held.supertypes() != declaration.supertypes()
        }) {
            return Err(unread(declaration.name().to_owned()));
        }
        objects.insert(declaration.key(), declaration);
    }
    let mut composites = BTreeMap::new();
    for declaration in existing.composites() {
        composites.insert(
            declaration.key(),
            declaration_copy::composite(declaration, bounds, storage)
                .map_err(|stop| stopped(span, stop))?,
        );
    }
    for declaration in declared.composites {
        if let Some(held) = composites.get(&declaration.key()) {
            if held.shape() != declaration.shape() {
                if verified_union_matches_resolved(held.shape(), declaration.shape()) {
                    continue;
                }
                return Err(unread(declaration.name().to_owned()));
            }
        }
        composites.insert(declaration.key(), declaration);
    }
    let spans = composites
        .values()
        .map(|declaration| declaration.name())
        .chain(objects.values().map(|declaration| declaration.name()))
        .map(|name| (name.to_owned(), span))
        .collect();
    readmit_package_environment(
        composites, objects, &spans, limits, bounds, storage, existing,
    )
}

/// The type environment the unit's clauses are typed against, with the staged
/// model admission whose completion waits for the conformance stage.
pub(crate) struct AdmittedTypes {
    pub(crate) types: TypeEnvironment,
    pub(crate) staged: Option<super::check::StagedTypes>,
}

/// Gives equivalent widening fields in descendants of `widened.owner` the
/// type and presence of `widened`, so the clause typer reads an environment
/// that admits them together. Fields with a different authored type or a
/// different redefinition chain are untouched. Staged admission keeps the
/// declared types; the conformance stage judges them. Returns whether any
/// field changed.
#[implements("NFR-141-AC-16")]
fn relax_widening(
    object_types: &mut [ObjectTypeDeclaration],
    declaration: &str,
    widened: &FieldRef,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    let Some((value_type, presence)) = object_types
        .iter()
        .find(|ty| ty.key() == widened.owner)
        .and_then(|ty| {
            ty.attributes()
                .iter()
                .find(|field| field.name() == widened.name)
        })
        .map(|field| {
            field
                .value_type()
                .checked_copy(bounds, storage)
                .map(|value_type| (value_type, field.presence()))
        })
        .transpose()?
    else {
        return Ok(false);
    };
    let mut chain = vec![widened.clone()];
    while let Some(next) = chain
        .last()
        .and_then(|link| {
            object_types
                .iter()
                .find(|ty| ty.key() == link.owner)
                .and_then(|ty| ty.attributes().iter().find(|f| f.name() == link.name))
        })
        .and_then(|field| field.redefines().cloned())
        .filter(|next| !chain.contains(next))
    {
        chain.push(next);
    }
    let source_shapes = object_types
        .iter()
        .filter(|ty| ty.name() == declaration)
        .flat_map(|ty| ty.attributes())
        .filter(|field| field.redefines().is_some_and(|link| chain.contains(link)))
        .filter(|field| field.value_type() != &value_type || field.presence() != presence)
        .map(|field| {
            field
                .value_type()
                .checked_copy(bounds, storage)
                .map(|value_type| (value_type, field.presence()))
        })
        .collect::<Result<Vec<_>, _>>()?;
    if source_shapes.is_empty() {
        return Ok(false);
    }

    let mut children_by_parent = BTreeMap::<EffectiveId, Vec<EffectiveId>>::new();
    for object_type in object_types.iter() {
        let child = object_type.key();
        for parent in object_type.supertypes() {
            children_by_parent
                .entry(parent.clone())
                .or_default()
                .push(child.clone());
        }
    }
    let mut descendants = BTreeSet::new();
    let mut pending = vec![widened.owner.clone()];
    while let Some(owner) = pending.pop() {
        if descendants.insert(owner.clone()) {
            pending.extend(
                children_by_parent
                    .get(&owner)
                    .into_iter()
                    .flatten()
                    .cloned(),
            );
        }
    }

    let mut changed = false;
    for object_type in object_types.iter_mut() {
        if !descendants.contains(&object_type.key()) {
            continue;
        }
        let attributes = object_type
            .attributes()
            .iter()
            .map(|field| {
                if let Some(link) = field.redefines().filter(|link| {
                    chain.contains(link)
                        && source_shapes.iter().any(|(source_type, source_presence)| {
                            field.value_type() == source_type
                                && field.presence() == *source_presence
                        })
                }) {
                    changed = true;
                    Ok(FieldDeclaration::new(
                        field.name(),
                        value_type.checked_copy(bounds, storage)?,
                        presence,
                    )
                    .with_redefines(link.clone()))
                } else {
                    declaration_copy::field(field, bounds, storage)
                }
            })
            .collect::<Result<Vec<_>, Stop>>()?;
        *object_type =
            ObjectTypeDeclaration::new(object_type.key(), object_type.name(), attributes)
                .with_supertypes(object_type.supertypes().to_vec());
    }
    Ok(changed)
}

/// Whether `child` differs from `target` only in collection cardinality: the
/// same element type and, when both are collections, the same collection kind.
fn differs_only_in_cardinality(child: &ValueType, target: &ValueType) -> bool {
    if child == target {
        return false;
    }
    let (child_element, child_kind) = match child {
        ValueType::Collection(collection) => (collection.element(), Some(collection.kind())),
        other => (other, None),
    };
    let (target_element, target_kind) = match target {
        ValueType::Collection(collection) => (collection.element(), Some(collection.kind())),
        other => (other, None),
    };
    child_element == target_element
        && (child_kind.is_none() || target_kind.is_none() || child_kind == target_kind)
}

/// Declares each field whose redefinition only narrows collection
/// cardinality with its target's collection type, for the type admission
/// alone. A bounded collection type has exactly one cardinality, and the
/// kernel's narrowing check accepts only equal collections, so the
/// narrowing itself is judged by the conformance stage from the child's own
/// declared multiplicity, which the domain package keeps. An element,
/// presence or reference widening stays declared and still refuses. The
/// target is matched by the key of the redefined member.
fn declare_cardinality_narrowing(
    object_types: &mut [ObjectTypeDeclaration],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), Stop> {
    let mut fields = object_types
        .iter()
        .map(|object_type| declaration_copy::fields(object_type.attributes(), bounds, storage))
        .collect::<Result<Vec<_>, _>>()?;
    let mut first_field_by_key = HashMap::new();
    for (owner, object_type) in object_types.iter().enumerate() {
        for (field, declaration) in object_type.attributes().iter().enumerate() {
            first_field_by_key
                .entry((object_type.key().clone(), declaration.name().to_owned()))
                .or_insert((owner, field));
        }
    }

    let mut children = fields
        .iter()
        .map(|owner_fields| vec![Vec::new(); owner_fields.len()])
        .collect::<Vec<_>>();
    for (owner, owner_fields) in fields.iter().enumerate() {
        for (field, declaration) in owner_fields.iter().enumerate() {
            let Some(target) = declaration.redefines() else {
                continue;
            };
            if let Some(&(target_owner, target_field)) =
                first_field_by_key.get(&(target.owner.clone(), target.name.clone()))
            {
                children[target_owner][target_field].push((owner, field));
            }
        }
    }

    let mut pending = fields
        .iter()
        .enumerate()
        .flat_map(|(owner, declarations)| (0..declarations.len()).map(move |field| (owner, field)))
        .collect::<VecDeque<_>>();
    let mut changed_owners = vec![false; object_types.len()];
    while let Some((owner, field)) = pending.pop_front() {
        let Some(target) = fields[owner][field]
            .redefines()
            .and_then(|target| first_field_by_key.get(&(target.owner.clone(), target.name.clone())))
            .map(|&(target_owner, target_field)| &fields[target_owner][target_field])
        else {
            continue;
        };
        let declaration = &fields[owner][field];
        if differs_only_in_cardinality(declaration.value_type(), target.value_type()) {
            let mut retargeted = FieldDeclaration::new(
                declaration.name(),
                target.value_type().checked_copy(bounds, storage)?,
                declaration.presence(),
            );
            if let Some(link) = declaration.redefines() {
                retargeted = retargeted.with_redefines(link.clone());
            }
            fields[owner][field] = retargeted;
            changed_owners[owner] = true;
            pending.extend(children[owner][field].iter().copied());
        }
    }

    for (index, (object_type, attributes)) in object_types.iter_mut().zip(fields).enumerate() {
        if changed_owners[index] {
            let updated =
                ObjectTypeDeclaration::new(object_type.key(), object_type.name(), attributes)
                    .with_supertypes(object_type.supertypes().to_vec());
            *object_type = updated;
        }
    }
    Ok(())
}

/// The admission loop with its registry constructor injected. Production
/// supplies the shared kernel constructor above; tests inject exact upstream
/// failures so the complete production failure mapping stays exercised.
fn admit_types_with<T>(
    mut declarations: Vec<CompositeDeclaration>,
    object_types: &[ObjectTypeDeclaration],
    spans: &BTreeMap<String, Span>,
    environment: TypeEnvironmentLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
    mut construct: impl FnMut(
        &[CompositeDeclaration],
        &[ObjectTypeDeclaration],
        TypeEnvironmentLimits,
        &Bounds,
        &StorageBudget,
    ) -> Result<T, EnvironmentError>,
) -> Result<T, AssemblyRefusal> {
    let mut errors = Vec::new();
    let mut set_aside_keys = Vec::new();
    loop {
        match construct(&declarations, object_types, environment, bounds, storage) {
            Ok(types) if errors.is_empty() => return Ok(types),
            Ok(_) => return refuse(errors),
            Err(EnvironmentError::Failure(EnvironmentFailure::Limit(limit))) => {
                // A ceiling. A ceiling names no
                // declaration and has no locus (FR-082, FR-096): the span is empty and
                // names no region, and the compile reports none.
                errors.push(AssemblyError {
                    cause: AssemblyCause::TypeLimit(stage_limit(limit)),
                    span: Span { start: 0, end: 0 },
                });
                return refuse(errors);
            }
            Err(EnvironmentError::Failure(EnvironmentFailure::Refused(invalid))) => {
                // The recursion rule refuses every declaration on the cycle,
                // once each, in the order the cycle names them (FR-316);
                // any other cause is its one declaration's.
                let mut named: Vec<&str> = Vec::new();
                match &invalid.cause {
                    DeclarationCause::Recursion { cycle, .. } => {
                        for name in cycle {
                            if !named.contains(&name.as_str()) {
                                named.push(name);
                            }
                        }
                    }
                    _ => named.push(&invalid.declaration),
                }
                let mut progressed = false;
                for name in named {
                    let before = declarations.len();
                    set_aside_keys.extend(
                        declarations
                            .iter()
                            .filter(|declaration| declaration.name() == name)
                            .map(CompositeDeclaration::key),
                    );
                    declarations.retain(|declaration| declaration.name() != name);
                    let set_aside = declarations.len() < before;
                    progressed |= set_aside;
                    // Only a name that an earlier round set aside is a
                    // consequence; a key no declaration ever held (a dangling
                    // field type or composite supertype) is its own refusal.
                    let consequence = set_aside
                        && matches!(
                            &invalid.cause,
                            DeclarationCause::UnknownDeclaration(missing)
                                if set_aside_keys.contains(missing)
                        );
                    if !consequence {
                        let span = spans
                            .get(name)
                            .copied()
                            .unwrap_or(Span { start: 0, end: 0 });
                        errors.push(AssemblyError {
                            cause: AssemblyCause::InvalidTypeDeclaration(InvalidDeclaration {
                                declaration: name.to_owned(),
                                cause: invalid.cause.clone(),
                            }),
                            span,
                        });
                    }
                }
                if !progressed {
                    return refuse(errors);
                }
            }
            Err(EnvironmentError::Stopped(stop)) => {
                errors.push(AssemblyError {
                    cause: AssemblyCause::Stopped(stop),
                    span: Span { start: 0, end: 0 },
                });
                return refuse(errors);
            }
        }
    }
}

/// One `import` the S4 source resolution admitted (ADR-015 D-1): the
/// library identity it names, the library's verified import view (ADR-011
/// §4), and the library's checked graph, compiled from source, which E3
/// types an imported name from (ADR-015 D-5).
#[derive(Clone)]
pub struct AdmittedImport {
    /// The library identity the import names.
    pub identity: LibraryName,
    /// The library's import view, read from its emitted v2 bytes.
    pub view: ImportView,
    /// The library's checked graph.
    pub graph: Arc<SourceCheckedGraph>,
}

filament_semantic_value::debug_with_struct!(AdmittedImport, "AdmittedImport" { identity: plain, view: with, graph: with });

impl PackageDeclarations {
    /// Assemble an admitted set of source units as one declaration namespace.
    /// Successful assembly sorts units by their `(authority, identity)`
    /// source reference before forms are combined; declaration names retain
    /// the source that contributed them so S3 can key nodes and source
    /// regions under that owner. If canonical assembly finds a quantity
    /// topology refusal, a noncanonical input is checked again in caller
    /// order so the first listed defect is reported. Admission of empty,
    /// duplicate, and colliding owners belongs to the spine's FR-480
    /// preflight stage.
    pub fn assemble_units(
        package_name: String,
        units: Vec<(RawSourceRef, ParsedUnit)>,
        models: impl Into<SelectedModels>,
        imports: Vec<AdmittedImport>,
        limits: AssemblyLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AssemblyRefusal> {
        let models = models.into();
        let mut canonical_units = units.clone();
        canonical_units.sort_by(|(left, _), (right, _)| left.cmp(right));
        let units_are_canonical = units
            .iter()
            .map(|(source, _)| source)
            .eq(canonical_units.iter().map(|(source, _)| source));

        let canonical_result = Self::assemble_units_in_order(
            package_name.clone(),
            canonical_units,
            models.clone(),
            imports.clone(),
            limits,
            bounds,
            storage,
        );

        // The aggregate quantity walk can contain independent defects in
        // different source units. When its canonical pass finds one, an
        // ordered pass selects the first such defect in the caller's list.
        // Successful packages are assembled only once and stay canonical.
        match canonical_result {
            Err(canonical_refusal)
                if !units_are_canonical
                    && canonical_refusal.errors().first().is_some_and(|error| {
                        matches!(
                            error.cause,
                            AssemblyCause::QuantityCycle { .. }
                                | AssemblyCause::UnitGraphTopology { .. }
                        )
                    }) =>
            {
                match Self::assemble_units_in_order(
                    package_name,
                    units,
                    models,
                    imports,
                    limits,
                    bounds,
                    storage,
                ) {
                    Err(ordered_refusal) => Err(ordered_refusal),
                    Ok(_) => Err(canonical_refusal),
                }
            }
            result => result,
        }
    }

    #[implements("FR-096-AC-1", "FR-302-AC-7")]
    fn assemble_units_in_order(
        package_name: String,
        units: Vec<(RawSourceRef, ParsedUnit)>,
        models: impl Into<SelectedModels>,
        imports: Vec<AdmittedImport>,
        limits: AssemblyLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AssemblyRefusal> {
        let Some((source, _)) = units.first() else {
            return Err(AssemblyRefusal::one(AssemblyError {
                cause: AssemblyCause::EmptyUnitList,
                span: Span { start: 0, end: 0 },
            }));
        };
        let source = source.clone();
        let mut source_owners = BTreeMap::new();
        let mut form_sources = Vec::new();
        let sources: Vec<_> = units.iter().map(|(source, _)| source.clone()).collect();
        let mut state_clause_index = 0usize;
        let mut time_source_index = 0usize;
        let mut equivalence_index = 0usize;
        let mut probabilistic_index = 0usize;
        let mut task_set_index = 0usize;
        for (source, unit) in &units {
            for form in unit.forms() {
                form_sources.push(source.clone());
                if matches!(
                    form.form(),
                    fsl_forms::DeclarationForm::Taskset(_)
                        | fsl_forms::DeclarationForm::Schedulable(_)
                        | fsl_forms::DeclarationForm::Response(_)
                        | fsl_forms::DeclarationForm::Release(_)
                        | fsl_forms::DeclarationForm::ModeSwitch(_)
                ) {
                    source_owners.insert(task_set_owner(task_set_index), source.clone());
                    task_set_index += 1;
                }
                if matches!(
                    form.form(),
                    fsl_forms::DeclarationForm::Random(_)
                        | fsl_forms::DeclarationForm::Reward(_)
                        | fsl_forms::DeclarationForm::Delay(_)
                        | fsl_forms::DeclarationForm::Workload(_)
                        | fsl_forms::DeclarationForm::Probabilistic(_)
                ) {
                    // FR-096: a site of the declaration is located in its own unit.
                    source_owners.insert(
                        format!("probabilistic {probabilistic_index}"),
                        source.clone(),
                    );
                    probabilistic_index += 1;
                }
                if matches!(form.form(), fsl_forms::DeclarationForm::StateClause(_)) {
                    source_owners
                        .insert(format!("state_clause:{state_clause_index}"), source.clone());
                    state_clause_index += 1;
                }
                if matches!(form.form(), fsl_forms::DeclarationForm::TimeSource(_)) {
                    source_owners.insert(time_source_owner(time_source_index), source.clone());
                    time_source_index += 1;
                }
                match form.form() {
                    fsl_forms::DeclarationForm::DimensionEquivalence(_) => {
                        source_owners.insert(
                            equivalence::source_owner_key(equivalence_index),
                            source.clone(),
                        );
                        equivalence_index += 1;
                    }
                    fsl_forms::DeclarationForm::Dimension(dimension) => {
                        source_owners.insert(dimension.name.name.clone(), source.clone());
                        source_owners.insert(
                            super::lowering::quantity_origin(
                                super::lowering::QuantityKind::Dimension,
                                &dimension.name.name,
                            ),
                            source.clone(),
                        );
                    }
                    fsl_forms::DeclarationForm::Unit(unit) => {
                        source_owners.insert(unit.name.name.clone(), source.clone());
                        source_owners.insert(
                            super::lowering::quantity_origin(
                                super::lowering::QuantityKind::Unit,
                                &unit.name.name,
                            ),
                            source.clone(),
                        );
                    }
                    fsl_forms::DeclarationForm::Composition(composition) => {
                        source_owners.insert(composition.name.name.clone(), source.clone());
                        source_owners.insert(
                            super::composition::declaration_origin(&composition.name.name),
                            source.clone(),
                        );
                    }
                    fsl_forms::DeclarationForm::Induction(induction) => {
                        source_owners.insert(
                            super::induction::declaration_origin(&induction.name.name),
                            source.clone(),
                        );
                    }
                    _ => {
                        if let Some(name) = form.declared_name() {
                            source_owners.insert(name.to_owned(), source.clone());
                        }
                    }
                }
            }
        }
        let combined = ParsedUnit::combine(units.into_iter().map(|(_, unit)| unit));
        Self::assemble_with_execution_points_and_cancel_and_owners(
            package_name,
            combined,
            models,
            imports,
            limits,
            AssemblyRun {
                bounds,
                storage,
                execution_points: BTreeMap::new(),
            },
            SourceUnits {
                form_sources,
                primary: source,
                sources,
                source_owners,
                authoring: None,
            },
        )
    }

    /// FR-091's assembler: the package declared by `unit`, the S2 output of
    /// the source unit `source` names, whose authority and identity are the
    /// owner of every declared node (ADR-013 O-04), over `models`, the
    /// domain packages I1 admitted for the unit's `model` declarations
    /// (`model::intake::admit_unit`). An admitted model whose alias no
    /// declaration of the unit spells binds nothing.
    ///
    /// `imports` are the imports the S4 source resolution admitted for the
    /// unit's `import` declarations (ADR-015 D-1); an `import` with no
    /// admitted entry of its identity is refused.
    pub fn assemble(
        source: RawSourceRef,
        package_name: String,
        unit: ParsedUnit,
        models: impl Into<SelectedModels>,
        imports: Vec<AdmittedImport>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AssemblyRefusal> {
        Self::assemble_with_limits(
            source,
            package_name,
            unit,
            models,
            imports,
            AssemblyLimits::default(),
            bounds,
            storage,
        )
    }

    /// [`Self::assemble`] under explicit `limits` (ADR-011 §2.3).
    #[allow(clippy::too_many_arguments)]
    pub fn assemble_with_limits(
        source: RawSourceRef,
        package_name: String,
        unit: ParsedUnit,
        models: impl Into<SelectedModels>,
        imports: Vec<AdmittedImport>,
        limits: AssemblyLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AssemblyRefusal> {
        Self::assemble_with_cancel(
            source,
            package_name,
            unit,
            models,
            imports,
            limits,
            bounds,
            storage,
        )
    }

    /// [`Self::assemble_with_limits`] under the caller's `bounds`, whose
    /// cancellation handle is polled at every type-environment step
    /// (FR-276), and live `storage`. A cancelled handle stops the assembly
    /// with the kernel's cancellation stop.
    #[allow(clippy::too_many_arguments)]
    pub fn assemble_with_cancel(
        source: RawSourceRef,
        package_name: String,
        unit: ParsedUnit,
        models: impl Into<SelectedModels>,
        imports: Vec<AdmittedImport>,
        limits: AssemblyLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AssemblyRefusal> {
        Self::assemble_with_execution_points_and_cancel(
            source,
            package_name,
            unit,
            models,
            imports,
            limits,
            AssemblyRun {
                bounds,
                storage,
                execution_points: BTreeMap::new(),
            },
        )
    }

    /// [`Self::assemble_with_cancel`] with accepted execution points keyed
    /// by exact authored state-clause name (FR-104-AC-15).
    #[implements("FR-096-AC-1", "FR-302-AC-7")]
    pub fn assemble_with_execution_points_and_cancel(
        source: RawSourceRef,
        package_name: String,
        unit: ParsedUnit,
        models: impl Into<SelectedModels>,
        imports: Vec<AdmittedImport>,
        limits: AssemblyLimits,
        run: AssemblyRun<'_>,
    ) -> Result<Self, AssemblyRefusal> {
        Self::assemble_observed(
            source,
            package_name,
            unit,
            models,
            imports,
            limits,
            run,
            None,
        )
    }

    /// Assemble the original declaration rows while observing an authoring query.
    #[allow(clippy::too_many_arguments)]
    pub fn assemble_for_authoring(
        source: RawSourceRef,
        package_name: String,
        unit: ParsedUnit,
        models: impl Into<SelectedModels>,
        imports: Vec<AdmittedImport>,
        limits: AssemblyLimits,
        run: AssemblyRun<'_>,
        authoring: super::AuthoringObservation,
    ) -> Result<Self, AssemblyRefusal> {
        Self::assemble_observed(
            source,
            package_name,
            unit,
            models,
            imports,
            limits,
            run,
            Some(authoring),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn assemble_observed(
        source: RawSourceRef,
        package_name: String,
        unit: ParsedUnit,
        models: impl Into<SelectedModels>,
        imports: Vec<AdmittedImport>,
        limits: AssemblyLimits,
        run: AssemblyRun<'_>,
        authoring: Option<super::AuthoringObservation>,
    ) -> Result<Self, AssemblyRefusal> {
        let form_sources = vec![source.clone(); unit.forms().len()];
        Self::assemble_with_execution_points_and_cancel_and_owners(
            package_name,
            unit,
            models,
            imports,
            limits,
            run,
            SourceUnits {
                form_sources,
                primary: source.clone(),
                sources: vec![source],
                source_owners: BTreeMap::new(),
                authoring,
            },
        )
    }

    #[implements("FR-091-AC-44")]
    #[implements("FR-104-AC-15")]
    #[implements("FR-276-AC-2", "FR-569-AC-11", "FR-531-AC-65", "FSpec-FR-322-AC-52")]
    fn assemble_with_execution_points_and_cancel_and_owners(
        package_name: String,
        unit: ParsedUnit,
        models: impl Into<SelectedModels>,
        imports: Vec<AdmittedImport>,
        limits: AssemblyLimits,
        run: AssemblyRun<'_>,
        source_units: SourceUnits,
    ) -> Result<Self, AssemblyRefusal> {
        let mut stage_0 = Self::assembly_stage_0(
            package_name,
            unit,
            models,
            imports,
            limits,
            run,
            source_units,
        )?;
        let (mut stage_1, quantity_result) = Self::assembly_stage_1(&mut stage_0)?;
        let mut stage_2 = Self::assembly_stage_2(&mut stage_0, &mut stage_1, quantity_result)?;
        let mut stage_3 = Self::assembly_stage_3(&mut stage_0, &mut stage_1, &mut stage_2)?;
        let stage_4 = Self::assembly_stage_4(&mut stage_0, &mut stage_1, &mut stage_3)?;
        Self::assembly_stage_5(stage_0, stage_1, stage_2, stage_3, stage_4)
    }

    /// Stage 0 of the assembly: take the inputs apart, parse the unit's forms
    /// and set up the source-owner tables and the selection lists.
    fn assembly_stage_0<'a>(
        package_name: String,
        unit: ParsedUnit,
        models: impl Into<SelectedModels>,
        imports: Vec<AdmittedImport>,
        limits: AssemblyLimits,
        run: AssemblyRun<'a>,
        source_units: SourceUnits,
    ) -> Result<AssemblyStage0<'a>, AssemblyRefusal> {
        let SourceUnits {
            form_sources,
            primary: source,
            sources,
            mut source_owners,
            authoring,
        } = source_units;
        let source_order: Vec<SourceOwner> = sources.iter().map(SourceOwner::from).collect();
        let AssemblyRun {
            bounds,
            storage,
            execution_points,
        } = run;
        let mut model_selection_units = unit.model_selection_units().to_vec();
        let repeated_model_selection_units = unit.repeated_model_selection_units().to_vec();
        let import_selection_units = unit.import_selection_units().to_vec();
        let mut errors: Vec<AssemblyError> = Vec::new();
        let (mut selections, forms) = unit.into_parts();
        // The models and the one meter their admission counted on; checking
        // continues that meter into the conformance stage.
        let SelectedModelsParts {
            entries: mut models,
            versions: model_versions,
            meter: mut model_meter,
            rows,
            record_clauses,
        } = models.into().into_parts();
        // FR-230 "Clock-typed positions": a package record type that holds a
        // clock is clock-bearing where the unit's own source writes it.
        let exact = Exact::new(bounds, storage);
        let mut package_bearing: BTreeSet<String> = BTreeSet::new();
        for selection in &selections.models {
            let Some(model) = models.iter().find(|model| {
                model.alias == selection.alias
                    && model.view.domain_package().model_selection.identity == selection.identity
            }) else {
                continue;
            };
            let admitted = AdmittedModel::from_view(&model.view, exact.bounds(), exact.storage())
                .map_err(|stop| stopped(selection.span, stop))?
                .with_alias(&selection.alias);
            package_bearing.extend(admitted.clock_bearing_record_names());
        }
        let model_selection_spans = selections
            .models
            .iter()
            .map(|selection| (selection.alias.clone(), selection.span))
            .collect();
        let unit = Unit::new(forms, &form_sources, package_bearing, model_selection_spans);
        if !unit.objects.is_empty() {
            source_name_collisions(&unit, &selections, &mut errors);
            if !errors.is_empty() {
                return refuse(errors);
            }
            // An empty owner map is the existing single-unit visibility marker.
            if !source_owners.is_empty() {
                for object in &unit.objects {
                    let defining_source = source_owners
                        .get(&object.name.name)
                        .unwrap_or(&source)
                        .clone();
                    for member in &object.members {
                        if let fsl_forms::ObjectMemberForm::Population(population) = member {
                            source_owners
                                .insert(population.name.name.clone(), defining_source.clone());
                        }
                    }
                }
            }
        }
        // FR-393: retain the parsed timed forms through S2. FR-230 checks
        // their meaning, including the facet gate, at S3.
        let owner = SourceOwner::from(&source);
        let source_node_owners: BTreeMap<String, SourceOwner> = source_owners
            .iter()
            .map(|(key, source)| (key.clone(), SourceOwner::from(source)))
            .collect();
        let mut admitted_source_owners: Vec<_> = source_owners
            .values()
            .map(|source| SourceOwner::from(source).node_owner(&package_name))
            .collect();
        admitted_source_owners.push(owner.node_owner(&package_name));
        let quantity_owners = OwnerSelection::new(admitted_source_owners);
        // The selections the sources make; the source models follow them.
        let domain_selections = selections.models.len();
        // FR-569: the unit's `object` declarations are one more selected
        // model, under the alias no `model` declaration can take.
        let mut source_object_identity_fields = BTreeMap::new();
        if !unit.objects.is_empty() {
            if errors.is_empty() {
                // An object type is visible only in the unit that declares
                // it: each declaring unit gets its own source model.
                let declared_types: BTreeSet<String> = unit.declared.keys().cloned().collect();
                let mut by_unit: BTreeMap<usize, Vec<fsl_forms::ObjectForm>> = BTreeMap::new();
                for object in &unit.objects {
                    let declaring = source_owners
                        .get(&object.name.name)
                        .and_then(|owner| sources.iter().position(|source| source == owner))
                        .unwrap_or(0);
                    by_unit.entry(declaring).or_default().push(object.clone());
                }
                for (position, (declaring, objects)) in by_unit.iter().enumerate() {
                    // The selected domain packages the declaring unit itself
                    // selects, whose types a source field, parameter or
                    // result may name.
                    let foreign_packages: Vec<(String, DomainPackage)> = unit_model_selections(
                        &selections.models,
                        domain_selections,
                        &model_selection_units,
                        &repeated_model_selection_units,
                        *declaring,
                    )
                    .into_iter()
                    .filter_map(|selection| {
                        let model = models.iter().find(|model| {
                            model.alias == selection.alias
                                && model.view.domain_package().model_selection.identity
                                    == selection.identity
                        })?;
                        Some((selection.alias.clone(), model.view.domain_package().clone()))
                    })
                    .collect();
                    let foreign: Vec<(&str, &DomainPackage)> = foreign_packages
                        .iter()
                        .map(|(alias, package)| (alias.as_str(), package))
                        .collect();
                    let identity = super::source_model::source_identity(&package_name, position);
                    if let Some((selection, model, identity_fields)) = source_model(
                        objects,
                        &declared_types,
                        &foreign,
                        identity,
                        &mut model_meter,
                        Exact::new(bounds, storage),
                        &mut errors,
                    ) {
                        source_object_identity_fields.extend(identity_fields);
                        selections.models.push(selection);
                        model_selection_units.push(*declaring);
                        models.push(model);
                    }
                }
            }
            if !errors.is_empty() {
                return refuse(errors);
            }
        }
        Ok(AssemblyStage0 {
            source,
            sources,
            source_owners,
            source_order,
            authoring,
            bounds,
            storage,
            execution_points,
            model_selection_units,
            repeated_model_selection_units,
            import_selection_units,
            errors,
            selections,
            models,
            model_versions,
            model_meter,
            rows,
            record_clauses,
            unit,
            owner,
            source_node_owners,
            quantity_owners,
            domain_selections,
            source_object_identity_fields,
            package_name,
            imports,
            limits,
        })
    }

    /// Stage 1 of the assembly: the unit's quantities import, each model
    /// selection's admission and every import, then the profile gates.
    fn assembly_stage_1(
        stage_0: &mut AssemblyStage0<'_>,
    ) -> Result<(AssemblyStage1, QuantityResult), AssemblyRefusal> {
        // The selected packages' dimensions, which a source dimension's
        // terms may name.
        let exact = Exact::new(stage_0.bounds, stage_0.storage);
        let mut selected = Vec::new();
        for selection in &stage_0.selections.models {
            let Some(model) = stage_0.models.iter().find(|model| {
                model.alias == selection.alias
                    && model.view.domain_package().model_selection.identity == selection.identity
            }) else {
                continue;
            };
            let admitted = AdmittedModel::from_view(&model.view, exact.bounds(), exact.storage())
                .map_err(|stop| stopped(selection.span, stop))?
                .with_alias(&selection.alias);
            selected.push((admitted, selection.span));
        }
        let imported = units::Imported::new(&selected, exact).map_err(|stop| {
            let span = stage_0
                .selections
                .models
                .first()
                .map_or(Span { start: 0, end: 0 }, |selection| selection.span);
            stopped(span, stop)
        })?;
        let quantity_result = units::assemble(
            &stage_0.unit.dimensions,
            &stage_0.unit.units,
            &imported,
            &stage_0.owner,
            &units::SourceDocuments {
                owners: &stage_0.source_node_owners,
                order: &stage_0.source_order,
            },
            &stage_0.package_name,
            stage_0.limits,
            exact,
        );
        // Each `model` declaration's admitted domain package, and its
        // object types by name.
        let mut admitted = Vec::with_capacity(stage_0.selections.models.len());
        let mut object_types = Vec::new();
        let mut model_composites = Vec::new();
        let mut model_variant_types = Vec::new();
        let mut model_scalars = Vec::new();
        let mut model_aliases = Vec::new();
        let mut model_records = ModelRecords::default();
        let mut model_relationships = Vec::new();
        let mut model_untyped_members = Vec::new();
        let mut operations = OperationTable::default();
        let mut object_spans = BTreeMap::new();
        let mut operation_clauses = Vec::new();
        let mut type_invariants = Vec::new();
        // Each package identity's position in `model_spellings`, projected
        // under the first alias that selects it; every unit's alias of the
        // same identity names the same declarations (FR-480 "Selections and
        // imports").
        let mut model_spellings = ModelSpellings::new(stage_0.source.clone());
        let mut packages: BTreeMap<&str, usize> = BTreeMap::new();
        // Each unit of the admitted graph by its node key, for the package
        // units a selection spells.
        let graph_unit_ids: BTreeMap<NodeKey, filament_exact::UnitId> = quantity_result
            .as_ref()
            .map(|quantities| {
                quantities
                    .graph
                    .units()
                    .map(|unit| (unit.key(), unit.id()))
                    .collect()
            })
            .unwrap_or_default();
        // The units of the selected packages, which a bare unit name reaches
        // only as `Alias::name`.
        let package_unit_ids: Vec<filament_exact::UnitId> = imported
            .units
            .values()
            .filter_map(|imported_unit| graph_unit_ids.get(&imported_unit.key).cloned())
            .collect();
        let model_units = quantity_result
            .as_ref()
            .ok()
            .map(|quantities| {
                super::check::declared_unit_ids(
                    &quantities.graph,
                    &package_unit_ids,
                    stage_0.bounds,
                    stage_0.storage,
                )
            })
            .transpose()
            .map_err(|stop| stopped(Span { start: 0, end: 0 }, stop))?
            .unwrap_or_default();
        for (selection, source_unit) in stage_0
            .selections
            .models
            .iter()
            .zip(&stage_0.model_selection_units)
        {
            let unit_source = stage_0.sources.get(*source_unit).unwrap_or(&stage_0.source);
            let Some(model) = stage_0.models.iter().find(|model| {
                model.alias == selection.alias
                    && model.view.domain_package().model_selection.identity == selection.identity
            }) else {
                model_spellings.bind_model(unit_source, &selection.alias, None);
                stage_0.errors.push(AssemblyError {
                    cause: AssemblyCause::UnadmittedModel {
                        alias: selection.alias.clone(),
                    },
                    span: selection.span,
                });
                continue;
            };
            let mut declared =
                AdmittedModel::from_view(&model.view, exact.bounds(), exact.storage())
                    .map_err(|stop| stopped(selection.span, stop))?
                    .with_alias(&selection.alias);
            if super::source_model::is_source_alias(&selection.alias) {
                declared = declared.of_package(&stage_0.package_name);
            }
            // Units scope a source model only when the package has several.
            if super::source_model::is_source_alias(&selection.alias)
                && !stage_0.source_owners.is_empty()
            {
                declared = declared.declared_in(unit_source);
            }
            admitted.push(declared);
            // Model declarations select package-owned records by identity.
            // Several aliases may name that same package, but its type and
            // population declarations contribute to the environment once,
            // under its first alias; a further alias spells the same
            // declarations.
            if let Some(package) = packages.get(selection.identity.as_str()) {
                model_spellings.bind_model(unit_source, &selection.alias, Some(*package));
                continue;
            }
            let package =
                model_spellings.add_package(model.view.domain_package().model_selection.clone());
            packages.insert(&selection.identity, package);
            model_spellings.bind_model(unit_source, &selection.alias, Some(package));
            let prefix = format!("{}::", selection.alias);
            model_spellings.set_units(
                package,
                imported
                    .units
                    .iter()
                    .filter_map(|(name, imported_unit)| {
                        let member = name.strip_prefix(&prefix)?;
                        let id = graph_unit_ids.get(&imported_unit.key)?.clone();
                        Some((member.to_owned(), id))
                    })
                    .collect(),
            );
            let domain_package = model.view.domain_package();
            model_spellings.set_domain_namespaces(package, domain_package);
            model_spellings.set_unbounded_rationals(
                package,
                domain_package
                    .records
                    .iter()
                    .filter_map(|record| match record {
                        DomainPackageRecord::ScalarType(scalar)
                            if matches!(
                                scalar.domain,
                                ScalarValueDomain::Rational { domain: None, .. }
                            ) =>
                        {
                            type_identity_segment(&scalar.key.package, &scalar.key.node)
                                .map(str::to_owned)
                        }
                        _ => None,
                    })
                    .collect(),
            );
            // A type of the package names a unit the compiling unit declares,
            // or else a unit the package's own document declares
            // (FR-505-AC-7, AC-9).
            let package_units = match admitted.last() {
                Some(admitted_model) => {
                    super::check::package_unit_ids(&model_units, admitted_model, exact)
                        .map_err(|stop| stopped(selection.span, stop))?
                }
                None => model_units.clone(),
            };
            // The source model's members may name the other selected models'
            // types; a domain package's own never do.
            let foreign_models: Vec<&SelectedModel> =
                if super::source_model::is_source_alias(&selection.alias) {
                    unit_model_selections(
                        &stage_0.selections.models,
                        stage_0.domain_selections,
                        &stage_0.model_selection_units,
                        &stage_0.repeated_model_selection_units,
                        *source_unit,
                    )
                    .into_iter()
                    .filter_map(|other| {
                        stage_0.models.iter().find(|candidate| {
                            candidate.alias == other.alias
                                && candidate.view.domain_package().model_selection.identity
                                    == other.identity
                        })
                    })
                    .collect()
                } else {
                    Vec::new()
                };
            match model_object_types(
                &selection.alias,
                model,
                selection.span,
                &mut operations,
                &package_units,
                &foreign_models,
                exact,
            ) {
                Ok(types) => {
                    let names = types
                        .package_names(&selection.alias, exact)
                        .map_err(|stop| stopped(selection.span, stop))?;
                    model_spellings.set_names(package, names);
                    for declaration in &types.objects {
                        object_spans.insert(declaration.name().to_owned(), selection.span);
                    }
                    object_types.extend(types.objects);
                    model_composites.extend(types.composites);
                    model_variant_types.extend(types.variant_types);
                    model_scalars.extend(types.scalars);
                    model_aliases.extend(types.model_aliases);
                    model_records.extend(types.model_records);
                    model_relationships.extend(types.relationships);
                    model_untyped_members.extend(types.untyped_members);
                    let handles = types.handles;
                    match operation_clause_declarations(
                        &selection.alias,
                        model,
                        &operations,
                        Exact::new(stage_0.bounds, stage_0.storage),
                    ) {
                        Ok(resolved) => operation_clauses.extend(resolved),
                        Err(cause) => stage_0.errors.push(AssemblyError {
                            cause,
                            span: selection.span,
                        }),
                    }
                    match type_invariant_declarations(
                        &selection.alias,
                        selection.span,
                        model,
                        &handles,
                    ) {
                        Ok(resolved) => type_invariants.extend(resolved),
                        Err(cause) => stage_0.errors.push(AssemblyError {
                            cause,
                            span: selection.span,
                        }),
                    }
                }
                Err(refused) => stage_0.errors.extend(refused),
            }
        }
        // A later unit that repeats a kept selection (same alias, same
        // package) binds the alias in its own unit too.
        for (kept, source_unit) in &stage_0.repeated_model_selection_units {
            let (Some(selection), Some(unit_source)) = (
                stage_0.selections.models.get(*kept),
                stage_0.sources.get(*source_unit),
            ) else {
                continue;
            };
            let package = packages.get(selection.identity.as_str()).copied();
            model_spellings.bind_model(unit_source, &selection.alias, package);
        }
        for (import, source_unit) in stage_0
            .selections
            .imports
            .iter()
            .zip(&stage_0.import_selection_units)
        {
            if let (Some(alias), Some(unit_source)) =
                (&import.alias, stage_0.sources.get(*source_unit))
            {
                model_spellings.bind_other(unit_source, alias);
            }
        }

        // Selection aliases are unique within a unit, and a `using` alias
        // names one of its profile selections.
        let mut aliases: BTreeMap<&str, Vec<(Span, Option<usize>)>> = BTreeMap::new();
        for (alias, span, source_unit) in stage_0
            .selections
            .profiles
            .iter()
            .map(|profile| (profile.selection.alias.as_str(), profile.span, None))
            .chain(
                stage_0
                    .selections
                    .imports
                    .iter()
                    .zip(&stage_0.import_selection_units)
                    .filter_map(|(import, source_unit)| {
                        Some((import.alias.as_deref()?, import.span, Some(*source_unit)))
                    }),
            )
            .chain(
                stage_0
                    .selections
                    .models
                    .iter()
                    .zip(&stage_0.model_selection_units)
                    .map(|(model, source_unit)| {
                        (model.alias.as_str(), model.span, Some(*source_unit))
                    }),
            )
        {
            aliases.entry(alias).or_default().push((span, source_unit));
        }
        for (alias, entries) in &aliases {
            let units: Option<Vec<_>> = entries.iter().map(|(s, u)| Some((*s, (*u)?))).collect();
            let duplicate = if let Some(units) = units {
                let mut spans_by_unit = BTreeMap::<usize, Vec<Span>>::new();
                for (span, source_unit) in units {
                    spans_by_unit.entry(source_unit).or_default().push(span);
                }
                spans_by_unit
                    .into_values()
                    .find(|spans| spans.len() > 1)
                    .map(|spans| (spans.clone(), spans[1]))
            } else if entries.len() > 1 {
                Some((
                    entries.iter().map(|(span, _)| *span).collect(),
                    entries[1].0,
                ))
            } else {
                None
            };
            if let Some((spans, second)) = duplicate {
                stage_0.errors.push(AssemblyError {
                    cause: AssemblyCause::DuplicateAlias {
                        alias: (*alias).to_owned(),
                        spans,
                    },
                    span: second,
                });
            }
        }
        let mut qualified = BTreeMap::new();
        for (index, import) in stage_0.selections.imports.iter().enumerate() {
            let admitted = stage_0
                .imports
                .iter()
                .find(|admitted| admitted.identity.as_str() == import.identity);
            if let (Some(admitted), Some(alias)) = (admitted, &import.alias) {
                qualified.insert(alias.clone(), admitted.clone());
                if let Some(source) = stage_0
                    .import_selection_units
                    .get(index)
                    .and_then(|source_unit| stage_0.sources.get(*source_unit))
                {
                    qualified.insert(
                        super::check::source_import_key(source, alias),
                        admitted.clone(),
                    );
                }
            }
            if admitted.is_none() {
                stage_0.errors.push(AssemblyError {
                    cause: AssemblyCause::UnsuppliedImport {
                        identity: import.identity.clone(),
                    },
                    span: import.span,
                });
            }
        }
        let predicates = predicate_names(&stage_0.unit.functions);
        // FR-326: a `temporal` clause's `using` alias names one of the
        // unit's profile selections, as a function's does. Which temporal
        // profile the clause is checked under is the unit's, not the
        // alias's (ADR-014 A-2), and `check::temporal_clause` decides it.
        for clause in &stage_0.unit.temporal_clauses {
            let using = &clause.form.profile;
            if !stage_0
                .selections
                .profiles
                .iter()
                .any(|profile| profile.selection.alias == using.alias)
            {
                stage_0.errors.push(AssemblyError {
                    cause: AssemblyCause::UndeclaredAlias {
                        alias: using.alias.clone(),
                    },
                    span: using.span,
                });
            }
        }
        // FR-172: a `hyper` clause's and a `relation`'s `using` alias names one
        // of the unit's profile selections, as a `temporal` clause's does.
        for clause in &stage_0.unit.hyper_clauses {
            let using = clause.profile();
            let selected = stage_0
                .selections
                .profiles
                .iter()
                .find(|profile| profile.selection.alias == using.alias);
            if selected.is_none() {
                stage_0.errors.push(AssemblyError {
                    cause: AssemblyCause::UndeclaredAlias {
                        alias: using.alias.clone(),
                    },
                    span: using.span,
                });
            }
            if let (
                Some(query),
                Some(selected),
                super::hyper_clause::HyperDeclaration::Relation(form),
            ) = (&stage_0.authoring, selected, clause)
            {
                let owner = stage_0
                    .source_owners
                    .get(&form.name.name)
                    .unwrap_or(&stage_0.source);
                if query.source().reference() == owner {
                    query.context(form.span, selected, true, &stage_0.selections.profiles);
                }
            }
        }
        // FR-304: an `abstraction` declaration's `using` alias names one of
        // the unit's profile selections.
        for abstraction in &stage_0.unit.abstractions {
            if !stage_0
                .selections
                .profiles
                .iter()
                .any(|profile| profile.selection.alias == abstraction.profile.alias)
            {
                stage_0.errors.push(AssemblyError {
                    cause: AssemblyCause::UndeclaredAlias {
                        alias: abstraction.profile.alias.clone(),
                    },
                    span: abstraction.profile.span,
                });
            }
        }
        // FR-361: S3 refuses each model construct the unit writes unless its
        // header selects the model profile.
        stage_0.errors.extend(model_gate::refusals(
            &stage_0.selections.profiles,
            &model_gate::Declarations {
                abstractions: &stage_0.unit.abstractions,
                guarantees: &stage_0.unit.guarantees,
                compositions: &stage_0.unit.compositions,
                functions: &stage_0.unit.functions,
                state_clauses: &stage_0.unit.state_clauses,
                operation_bodies: &stage_0.unit.operation_bodies,
            },
        ));
        let selects_model = model_gate::selects_model(&stage_0.selections.profiles);
        let mut function_selections = BTreeMap::new();
        for (index, function) in stage_0.unit.functions.iter().enumerate() {
            if let Some(using) = function.using() {
                // A duplicate alias is already refused above, so the first
                // profile named `alias` is the only one that can be chosen
                // when the unit assembles.
                match stage_0
                    .selections
                    .profiles
                    .iter()
                    .find(|profile| profile.selection.alias == using.alias)
                {
                    Some(profile) => {
                        if super::integer_division_role(&profile.selection.identity).is_some() {
                            stage_0.errors.push(AssemblyError {
                                span: using.span,
                                cause: AssemblyCause::Profile(Box::new(super::ProfileRefusal {
                                    alias: using.alias.clone(),
                                    identity_span: using.span,
                                    selected: profile.selection.identity.clone(),
                                    required_role: crate::value::definition::DefinitionRole::Root,
                                    root: crate::value::definition::DefinitionRole::Root
                                        .reference(),
                                    cause: super::ProfileCause::WrongSelectionRole,
                                    supplied_by: None,
                                })),
                            });
                        }
                        function_selections.insert(index, profile.clone());
                        // FR-110 "Layer selection".
                        if let Some(layer) = HeaderLayer::from_identity(&profile.selection.identity)
                        {
                            let selected_admission =
                                LayerAdmission::new(layer, &predicates, selects_model);
                            let widens_body = selects_model
                                && selected_admission.body_needs_model_family(function);
                            if let (Some(query), Some(spans)) =
                                (stage_0.authoring.as_ref(), function.spans())
                            {
                                let own_source = stage_0
                                    .source_owners
                                    .get(&function.name)
                                    .unwrap_or(&stage_0.source);
                                if query.source().reference() == own_source {
                                    let effective_body = widens_body
                                        && spans
                                            .body
                                            .span(spans.body.root())
                                            .is_some_and(|span| query.contains(span));
                                    query.context(
                                        spans.declaration,
                                        profile,
                                        effective_body,
                                        &stage_0.selections.profiles,
                                    );
                                }
                            }
                            if widens_body {
                                let model_admission = LayerAdmission::new(
                                    HeaderLayer::ModelComplete,
                                    &predicates,
                                    selects_model,
                                );
                                stage_0.errors.extend(
                                    selected_admission
                                        .function_with_body_admission(function, &model_admission),
                                );
                            } else {
                                stage_0.errors.extend(selected_admission.function(function));
                            }
                        }
                    }
                    None => stage_0.errors.push(AssemblyError {
                        cause: AssemblyCause::UndeclaredAlias {
                            alias: using.alias.clone(),
                        },
                        span: using.span,
                    }),
                }
            }
        }

        // A declared type is named by its declared name alone (its handle,
        // its region, every reference to it), so a name binds one
        // declaration: every declaration after the first is refused, in
        // whichever order the declarations are written.
        for (name, declared) in &stage_0.unit.declared {
            let candidates: Vec<Span> = declared.iter().map(|(_, span)| *span).collect();
            for (_, span) in declared.iter().skip(1) {
                stage_0.errors.push(AssemblyError {
                    cause: AssemblyCause::AmbiguousTypeName {
                        name: name.clone(),
                        candidates: candidates.clone(),
                        native: false,
                    },
                    span: *span,
                });
            }
        }

        // An enum names each case once.
        for enumeration in &stage_0.unit.enums {
            let mut spans: BTreeMap<&str, Vec<Span>> = BTreeMap::new();
            for member in &enumeration.members {
                spans
                    .entry(member.case.name.as_str())
                    .or_default()
                    .push(member.case.span);
            }
            for (case, spans) in spans {
                if let [_, second, ..] = spans.as_slice() {
                    stage_0.errors.push(AssemblyError {
                        cause: AssemblyCause::DuplicateEnumMember {
                            enumeration: enumeration.name.name.clone(),
                            case: case.to_owned(),
                            spans: spans.clone(),
                        },
                        span: *second,
                    });
                }
            }
        }
        Ok((
            AssemblyStage1 {
                admitted,
                object_types,
                model_composites,
                model_variant_types,
                model_scalars,
                model_aliases,
                model_records,
                model_relationships,
                model_untyped_members,
                operations,
                object_spans,
                operation_clauses,
                type_invariants,
                model_spellings,
                package_unit_ids,
                qualified,
                function_selections,
            },
            quantity_result,
        ))
    }

    /// Stage 2 of the assembly: the unit's quantities, names, enums and
    /// composite handles.
    fn assembly_stage_2(
        stage_0: &mut AssemblyStage0<'_>,
        stage_1: &mut AssemblyStage1,
        quantity_result: QuantityResult,
    ) -> Result<AssemblyStage2, AssemblyRefusal> {
        // The unit's dimensions and units, admitted under its owner, and its
        // dimension equivalences over them and those of its selected
        // packages, in FR-091's phases: the base pairs before the first
        // dimension turn, every other pair after the last.
        let exact = Exact::new(stage_0.bounds, stage_0.storage);
        let owners = std::mem::take(&mut stage_0.quantity_owners);
        let (quantities, equivalences) = match quantity_result {
            Ok(quantities) => {
                let equivalences = equivalence::assemble(
                    &stage_0.unit.equivalences,
                    equivalence::SourceView::Admitted(&quantities),
                    &stage_1.admitted,
                    equivalence::Ownership {
                        owner: &stage_0.owner,
                        source_owners: &stage_0.source_node_owners,
                        units: &stage_0.source_owners,
                        spellings: &stage_1.model_spellings,
                        package_name: &stage_0.package_name,
                    },
                    stage_0.limits,
                    equivalence::Phase::All,
                    exact,
                )
                .unwrap_or_else(|found| {
                    stage_0.errors.extend(found);
                    Vec::new()
                });
                (Some(quantities), equivalences)
            }
            Err(refused) => {
                let base = equivalence::assemble(
                    &stage_0.unit.equivalences,
                    equivalence::SourceView::Provisional(&refused.provisional),
                    &stage_1.admitted,
                    equivalence::Ownership {
                        owner: &stage_0.owner,
                        source_owners: &stage_0.source_node_owners,
                        units: &stage_0.source_owners,
                        spellings: &stage_1.model_spellings,
                        package_name: &stage_0.package_name,
                    },
                    stage_0.limits,
                    equivalence::Phase::Base,
                    exact,
                )
                .err()
                .unwrap_or_default();
                // A base-pair refusal comes before the first turn, so it
                // stands in for the turns' topology defects.
                let topology_only = refused.topology && !base.is_empty();
                if !topology_only {
                    stage_0.errors.extend(refused.errors);
                }
                stage_0.errors.extend(base);
                (None, Vec::new())
            }
        };

        let runtime_units = if let Some(quantities) = quantities.as_ref() {
            let span = equivalences
                .first()
                .map_or(Span { start: 0, end: 0 }, |equivalence| equivalence.span);
            let (bounds, storage) = (stage_0.bounds, stage_0.storage);
            let memberships = EquivalenceClasses::new(&equivalences, bounds, storage)
                .and_then(|classes| classes.memberships(bounds, storage))
                .map_err(|stop| stopped(span, stop))?;
            let graph = quantities
                .graph
                .with_dimension_equivalences(&memberships, bounds, storage)
                .map_err(|error| match error {
                    filament_semantic_value::unit::DimensionEquivalenceError::Refused(refusal) => {
                        AssemblyRefusal::one(AssemblyError {
                            span,
                            cause: AssemblyCause::DimensionClassProjection(refusal),
                        })
                    }
                    filament_semantic_value::unit::DimensionEquivalenceError::Stopped(stop) => {
                        stopped(span, stop)
                    }
                })?;
            filament_semantic_value::quantity::UnitTable::declared(&graph, bounds, storage)
                .map_err(|stop| stopped(span, stop))?
        } else {
            filament_semantic_value::quantity::UnitTable::default()
        };

        let mut ambiguous_units: BTreeMap<String, Vec<Span>> = BTreeMap::new();
        for declared in &stage_0.unit.units {
            ambiguous_units
                .entry(declared.name.name.clone())
                .or_default()
                .push(declared.name.span);
        }
        ambiguous_units.retain(|_, candidates| candidates.len() > 1);
        let mut names = Names {
            unit_table: std::cell::RefCell::new(runtime_units),
            units: quantities
                .as_ref()
                .map(|assembled| {
                    super::check::declared_unit_ids(
                        &assembled.graph,
                        &stage_1.package_unit_ids,
                        stage_0.bounds,
                        stage_0.storage,
                    )
                })
                .transpose()
                .map_err(|stop| stopped(Span { start: 0, end: 0 }, stop))?
                .unwrap_or_default(),
            ambiguous_units,
            ..Names::default()
        };

        // Every type form names declarations of the unit or admitted model
        // object and record/event types.
        for alias in &stage_0.unit.aliases {
            check_names(
                exact,
                &stage_0.unit,
                &names,
                &stage_1.model_spellings,
                stage_0.source_owners.get(&alias.name.name),
                &stage_1.qualified,
                &alias.target,
                &mut stage_0.errors,
            );
        }
        for composite in &stage_0.unit.composites {
            match &composite.members {
                Members::Record(fields) => {
                    for field in fields {
                        check_names(
                            exact,
                            &stage_0.unit,
                            &names,
                            &stage_1.model_spellings,
                            stage_0.source_owners.get(&composite.name.name),
                            &stage_1.qualified,
                            &field.type_form,
                            &mut stage_0.errors,
                        );
                    }
                }
                Members::Tuple(elements) => {
                    for element in elements {
                        check_names(
                            exact,
                            &stage_0.unit,
                            &names,
                            &stage_1.model_spellings,
                            stage_0.source_owners.get(&composite.name.name),
                            &stage_1.qualified,
                            element,
                            &mut stage_0.errors,
                        );
                    }
                }
                Members::Union(members) => {
                    for payload in members.iter().flat_map(|member| &member.payload) {
                        check_names(
                            exact,
                            &stage_0.unit,
                            &names,
                            &stage_1.model_spellings,
                            stage_0.source_owners.get(&composite.name.name),
                            &stage_1.qualified,
                            payload,
                            &mut stage_0.errors,
                        );
                    }
                }
            }
        }
        for function in &stage_0.unit.functions {
            for form in signature_type_forms(function) {
                check_names(
                    exact,
                    &stage_0.unit,
                    &names,
                    &stage_1.model_spellings,
                    stage_0.source_owners.get(&function.name),
                    &stage_1.qualified,
                    form,
                    &mut stage_0.errors,
                );
            }
            for form in body_type_forms(function) {
                check_names(
                    exact,
                    &stage_0.unit,
                    &names,
                    &stage_1.model_spellings,
                    stage_0.source_owners.get(&function.name),
                    &stage_1.qualified,
                    &form,
                    &mut stage_0.errors,
                );
            }
        }
        for (body_index, body) in stage_0.unit.operation_bodies.iter().enumerate() {
            for form in expression_type_forms([&body.body]) {
                check_names(
                    exact,
                    &stage_0.unit,
                    &names,
                    &stage_1.model_spellings,
                    stage_0
                        .unit
                        .operation_body_sources
                        .get(body_index)
                        .and_then(Option::as_ref),
                    &stage_1.qualified,
                    &form,
                    &mut stage_0.errors,
                );
            }
        }
        for claim in &stage_0.unit.state_graph_claims {
            let operands = super::state_graph_claim::predicates(&claim.kind)
                .into_iter()
                .flat_map(|(_, predicate)| &predicate.operands)
                .map(|operand| &operand.expression);
            for form in expression_type_forms(operands) {
                check_names(
                    exact,
                    &stage_0.unit,
                    &names,
                    &stage_1.model_spellings,
                    stage_0.source_owners.get(&claim.name.name),
                    &stage_1.qualified,
                    &form,
                    &mut stage_0.errors,
                );
            }
        }
        for clause in &stage_0.unit.state_clauses {
            for form in expression_type_forms([&clause.body]) {
                check_names(
                    exact,
                    &stage_0.unit,
                    &names,
                    &stage_1.model_spellings,
                    stage_0.source_owners.get(&clause.name.name),
                    &stage_1.qualified,
                    &form,
                    &mut stage_0.errors,
                );
            }
        }
        let ambiguous_quantity_uses: Vec<(String, Vec<Span>)> = stage_0
            .errors
            .iter()
            .filter_map(|error| match &error.cause {
                AssemblyCause::AmbiguousTypeName {
                    name,
                    candidates,
                    native: false,
                } if names.ambiguous_units.get(name) == Some(candidates) => {
                    Some((name.clone(), candidates.clone()))
                }
                _ => None,
            })
            .collect();
        stage_0.errors.retain(|error| match &error.cause {
            AssemblyCause::DuplicateQuantityName { name, spans } => !ambiguous_quantity_uses
                .iter()
                .any(|(used_name, candidates)| name == used_name && spans == candidates),
            _ => true,
        });
        if !stage_0.errors.is_empty() {
            return refuse(std::mem::take(&mut stage_0.errors));
        }
        let source_owner_for = |name: &str| {
            stage_0
                .source_owners
                .get(name)
                .map(SourceOwner::from)
                .unwrap_or_else(|| stage_0.owner.clone())
        };

        // Each declared record and tuple's handle, over the unit's owner.
        // Each enum, admitted under the unit's owner: its declaration key
        // and its members' keys are minted here (FB-13).
        let mut enums = Vec::with_capacity(stage_0.unit.enums.len());
        for enumeration in &stage_0.unit.enums {
            let declaration_owner = source_owner_for(&enumeration.name.name);
            match admit_enum(
                enumeration,
                &declaration_owner,
                &stage_0.package_name,
                &owners,
                exact,
            ) {
                Ok(binding) => {
                    if let Some(query) = &stage_0.authoring {
                        if query.admit_source_work() {
                            names.authoring_enum_rows.push(binding.declaration.key());
                        }
                        let mut authored = Vec::new();
                        for member in &enumeration.members {
                            if !query.admit_source_work() {
                                break;
                            }
                            authored.push(member);
                        }
                        if !enumeration.ordered {
                            authored.sort_unstable_by(|left, right| {
                                left.case.name.cmp(&right.case.name)
                            });
                        }
                        for (member, form) in binding.members.iter().zip(authored) {
                            query.definition(
                                super::authoring::Target::EnumCase(
                                    binding.declaration.key(),
                                    member.member(),
                                ),
                                form.case.span,
                            );
                        }
                        query.definition(
                            super::authoring::Target::Declaration(binding.declaration.key()),
                            enumeration.name.span,
                        );
                    }
                    names
                        .types
                        .entry(enumeration.name.name.clone())
                        .or_default()
                        .push(ValueType::Enum(binding.shape()));
                    enums.push(binding);
                }
                Err(NominalRefusal::Stopped(stop)) => {
                    return Err(stopped(enumeration.name.span, stop))
                }
                Err(refusal) => stage_0.errors.push(AssemblyError {
                    cause: AssemblyCause::nominal(refusal),
                    span: enumeration.name.span,
                }),
            }
        }
        let mut handles = Vec::with_capacity(stage_0.unit.composites.len());
        for composite in &stage_0.unit.composites {
            let declaration_owner = source_owner_for(&composite.name.name);
            let handle = declaration_owner
                .node_owner(&stage_0.package_name)
                .declared_type_handle(&composite.name.name, exact.bounds(), exact.storage())
                .map_err(|stop| stopped(composite.name.span, stop))?;
            if let Some(query) = &stage_0.authoring {
                query.definition(
                    super::authoring::Target::Declaration(handle.clone()),
                    composite.name.span,
                );
                if let Members::Union(members) = &composite.members {
                    for (position, member) in members.iter().enumerate() {
                        if !query.admit_source_work() {
                            break;
                        }
                        query.definition(
                            super::authoring::Target::UnionMember(handle.clone(), position),
                            member.name.span,
                        );
                    }
                }
            }
            names
                .types
                .entry(composite.name.name.clone())
                .or_default()
                .push(ValueType::Composite(handle.clone()));
            handles.push(handle);
        }
        if !stage_0.errors.is_empty() {
            return refuse(std::mem::take(&mut stage_0.errors));
        }
        Ok(AssemblyStage2 {
            quantities,
            equivalences,
            names,
            enums,
            handles,
        })
    }

    /// Stage 3 of the assembly: alias resolution, composite declarations,
    /// signatures and the type spans.
    fn assembly_stage_3(
        stage_0: &mut AssemblyStage0<'_>,
        stage_1: &mut AssemblyStage1,
        stage_2: &mut AssemblyStage2,
    ) -> Result<AssemblyStage3, AssemblyRefusal> {
        let exact = Exact::new(stage_0.bounds, stage_0.storage);
        // Aliases, each after every alias it names; a cycle is refused.
        let edges: Vec<Vec<usize>> = stage_0
            .unit
            .aliases
            .iter()
            .map(|alias| named_aliases(&stage_0.unit, &alias.target))
            .collect();
        let mut resolved: Vec<Option<ValueType>> = std::iter::repeat_with(|| None)
            .take(stage_0.unit.aliases.len())
            .collect();
        let mut failed = vec![false; stage_0.unit.aliases.len()];
        for component in strongly_connected(&edges) {
            let cyclic = component.len() > 1
                || component
                    .first()
                    .is_some_and(|member| edges[*member].contains(member));
            if cyclic {
                let members: BTreeSet<usize> = component.iter().copied().collect();
                let mut cycle = Vec::new();
                for &member in &component {
                    failed[member] = true;
                    for &target in &edges[member] {
                        if members.contains(&target) {
                            cycle.push((
                                stage_0.unit.aliases[member].name.name.clone(),
                                stage_0.unit.aliases[target].name.name.clone(),
                            ));
                        }
                    }
                }
                cycle.sort();
                cycle.dedup();
                let first = component.iter().min().copied().unwrap_or_default();
                stage_0.errors.push(AssemblyError {
                    cause: AssemblyCause::AliasCycle { edges: cycle },
                    span: stage_0.unit.aliases[first].name.span,
                });
                continue;
            }
            for member in component {
                if edges[member].iter().any(|target| failed[*target]) {
                    failed[member] = true;
                    continue;
                }
                let alias = &stage_0.unit.aliases[member];
                let alias_names = stage_2
                    .names
                    .in_unit(
                        &stage_1.model_spellings,
                        stage_0.source_owners.get(&alias.name.name),
                        exact,
                    )
                    .with_authoring(stage_0.authoring.as_ref(), &stage_0.unit);
                match resolve_form(&alias_names, &alias.target) {
                    Ok(value_type) => {
                        if let Some(query) = &stage_0.authoring {
                            query.alias(
                                member,
                                alias.name.span,
                                &stage_0.package_name,
                                &value_type,
                            );
                        }
                        stage_2
                            .names
                            .types
                            .entry(alias.name.name.clone())
                            .or_default()
                            .push(
                                value_type
                                    .checked_copy(exact.bounds(), exact.storage())
                                    .map_err(|stop| stopped(alias.name.span, stop))?,
                            );
                        resolved[member] = Some(value_type);
                    }
                    Err(error) => {
                        failed[member] = true;
                        stage_0.errors.push(resolution_error(&stage_0.unit, error));
                    }
                }
            }
        }
        let mut source_operation_spans = BTreeMap::new();
        if stage_0.errors.is_empty() {
            source_operation_spans = resolve_source_object_members(
                SourceObjectTypeContext {
                    object_sources: &stage_0.unit.object_sources,
                    authoring: stage_0.authoring.as_ref(),
                    unit: &stage_0.unit,
                    names: &stage_2.names,
                    spellings: &stage_1.model_spellings,
                    source_owners: &stage_0.source_owners,
                    exact,
                },
                &mut stage_0.models,
                &mut stage_1.object_types,
                &mut stage_1.operations,
                &mut stage_0.errors,
            );
        }
        if !stage_0.errors.is_empty() {
            return refuse(std::mem::take(&mut stage_0.errors));
        }

        for model in &stage_0.models {
            if model.alias.is_empty() {
                let source_names = stage_2.names.in_unit(&stage_1.model_spellings, None, exact);
                let (clock_roots, needed_clock_types) = clock_forms::needed_types(
                    &stage_0.unit.source_types,
                    &source_names,
                    model.view.domain_package(),
                );
                let mut inherited_clock_layouts = BTreeMap::new();
                for held in stage_1
                    .admitted
                    .iter()
                    .filter(|held| held.alias() != Some(""))
                {
                    inherited_clock_layouts.extend(
                        held.value_clock_layouts(&needed_clock_types, exact)
                            .map_err(|stop| stopped(Span { start: 0, end: 0 }, stop))?,
                    );
                }
                for held in stage_1.admitted.iter_mut().filter(|held| {
                    held.alias() == Some("")
                        && held.selection() == &model.view.domain_package().model_selection
                }) {
                    let mut field_spans = BTreeMap::new();
                    for object in &stage_0.unit.objects {
                        let owner = model
                            .view
                            .domain_package()
                            .records
                            .iter()
                            .find_map(|record| match record {
                                DomainPackageRecord::ObjectType(ty)
                                    if type_identity_segment(&ty.key.package, &ty.key.node)
                                        == Some(object.name.name.as_str()) =>
                                {
                                    Some(&ty.key)
                                }
                                _ => None,
                            });
                        if let Some(owner) = owner {
                            for member in &object.members {
                                if let ObjectMemberForm::Field(field) = member {
                                    field_spans.insert(
                                        source_member_declaration_key(owner, &field.name.name),
                                        field.span,
                                    );
                                }
                            }
                        }
                    }
                    held.refresh_source_view(
                        &model.view,
                        clock_forms::source_places(
                            &stage_0.unit.source_types,
                            &source_names,
                            &inherited_clock_layouts,
                            &clock_roots,
                        )
                        .map_err(|stop| stopped(Span { start: 0, end: 0 }, stop))?,
                        field_spans,
                        exact,
                    )
                    .map_err(|stop| stopped(Span { start: 0, end: 0 }, stop))?;
                }
            }
        }

        // Records and tuples.
        let mut declarations =
            Vec::with_capacity(stage_0.unit.composites.len() + stage_1.model_composites.len());
        declarations.extend(std::mem::take(&mut stage_1.model_composites));
        let mut declared_type_spans: BTreeMap<String, Span> = stage_0
            .unit
            .enums
            .iter()
            .map(|enumeration| (enumeration.name.name.clone(), enumeration.name.span))
            .collect();
        declared_type_spans.extend(stage_0.unit.inductions.iter().map(|induction| {
            (
                super::induction::declaration_origin(&induction.name.name),
                induction.name.span,
            )
        }));
        declared_type_spans.extend(
            stage_0
                .unit
                .objects
                .iter()
                .map(|object| (object.name.name.clone(), object.name.span)),
        );
        declared_type_spans.extend(stage_0.unit.objects.iter().flat_map(|object| {
            object.members.iter().filter_map(|member| match member {
                fsl_forms::ObjectMemberForm::Population(population) => {
                    Some((population.name.name.clone(), population.name.span))
                }
                _ => None,
            })
        }));
        declared_type_spans.extend(
            stage_0
                .unit
                .aliases
                .iter()
                .map(|alias| (alias.name.name.clone(), alias.name.span)),
        );
        // FR-094: generated roots for selected model declarations are located
        // at the source `model` selection that admits their package.
        declared_type_spans.extend(stage_0.unit.model_selection_spans.clone());
        // A dimension's and a unit's declaration occurrence is located at its
        // name, under the namespace it is declared in (FR-094), so a record
        // named like a unit does not share its position.
        declared_type_spans.extend(stage_0.unit.dimensions.iter().map(|dimension| {
            (
                super::lowering::quantity_origin(
                    super::lowering::QuantityKind::Dimension,
                    &dimension.name.name,
                ),
                dimension.name.span,
            )
        }));
        declared_type_spans.extend(stage_0.unit.units.iter().map(|declared| {
            (
                super::lowering::quantity_origin(
                    super::lowering::QuantityKind::Unit,
                    &declared.name.name,
                ),
                declared.name.span,
            )
        }));
        // The `[N]` of each `bound` is located under its label (FR-380), the
        // position its population node's `Type` occurrence resolves to.
        declared_type_spans.extend(stage_0.unit.population_bounds.iter().map(|bound| {
            (
                super::lowering::bound_origin(&bound.label.name),
                bound.bracketed,
            )
        }));
        // A selected model's alias is the declaration-site locus for model
        // graph roots that have no value or function occurrence of their own.
        // `Origin::TypeDeclaration` resolves this same span table, so such a
        // generated occurrence remains source-located rather than becoming an
        // `UnlocatedOccurrence` at emission.
        declared_type_spans.extend(
            stage_0
                .selections
                .models
                .iter()
                .map(|selection| (selection.alias.clone(), selection.span)),
        );
        for (composite, handle) in stage_0.unit.composites.iter().zip(&stage_2.handles) {
            let names = stage_2
                .names
                .in_unit(
                    &stage_1.model_spellings,
                    stage_0.source_owners.get(&composite.name.name),
                    exact,
                )
                .with_authoring(stage_0.authoring.as_ref(), &stage_0.unit);
            let shape = match &composite.members {
                Members::Record(fields) => {
                    let mut declared = Vec::with_capacity(fields.len());
                    for (position, field) in fields.iter().enumerate() {
                        match resolve_form(&names, &field.type_form) {
                            Ok(value_type) => {
                                if let Some(query) = &stage_0.authoring {
                                    query.record_field_definition(
                                        composite.name.span,
                                        position,
                                        handle,
                                        &field.name,
                                    );
                                }
                                declared.push(FieldDeclaration::new(
                                    field.name.clone(),
                                    value_type,
                                    if field.optional {
                                        Presence::Optional
                                    } else {
                                        Presence::Required
                                    },
                                ));
                            }
                            Err(error) => {
                                stage_0.errors.push(resolution_error(&stage_0.unit, error))
                            }
                        }
                    }
                    CompositeShape::Record(declared)
                }
                Members::Tuple(elements) => {
                    let mut declared = Vec::with_capacity(elements.len());
                    for element in elements {
                        match resolve_form(&names, element) {
                            Ok(value_type) => declared.push(value_type),
                            Err(error) => {
                                stage_0.errors.push(resolution_error(&stage_0.unit, error))
                            }
                        }
                    }
                    CompositeShape::Tuple(declared)
                }
                Members::Union(forms) => {
                    let mut declared = Vec::with_capacity(forms.len());
                    for form in forms {
                        let mut payload = Vec::with_capacity(form.payload.len());
                        for position in &form.payload {
                            match resolve_form(&names, position) {
                                Ok(value_type) => payload.push(value_type),
                                Err(error) => {
                                    stage_0.errors.push(resolution_error(&stage_0.unit, error))
                                }
                            }
                        }
                        match exact
                            .identifier(&form.name.name)
                            .map_err(|stop| stopped(form.name.span, stop))?
                        {
                            Some(identifier) => {
                                declared
                                    .push(UnionMemberDeclaration::resolved(identifier, payload));
                            }
                            None => stage_0.errors.push(AssemblyError {
                                cause: AssemblyCause::handle(
                                    NodeKeyRefusal::InvalidQualifiedNameSegment {
                                        segment: form.name.name.clone(),
                                    },
                                ),
                                span: form.name.span,
                            }),
                        }
                    }
                    CompositeShape::Union(declared)
                }
            };
            declarations.push(CompositeDeclaration::new(
                handle.clone(),
                composite.name.name.clone(),
                shape,
            ));
            declared_type_spans.insert(composite.name.name.clone(), composite.name.span);
        }
        // Each clock-reading declaration's name, which locates a refusal of
        // the declaration as a whole (`timed_model::prepare`).
        for declaration in &stage_0.unit.clock_reading {
            if let Some(spans) = declaration.function.spans() {
                declared_type_spans.insert(
                    super::timed_model::clock_reading_site(&declaration.function.name),
                    spans.declaration,
                );
            }
        }

        // Each function's check-owned resolved signature.
        let mut signatures: Vec<ResolvedSignature> =
            Vec::with_capacity(stage_0.unit.functions.len());
        for function in &stage_0.unit.functions {
            let names = stage_2
                .names
                .in_unit(
                    &stage_1.model_spellings,
                    stage_0.source_owners.get(&function.name),
                    exact,
                )
                .with_authoring(stage_0.authoring.as_ref(), &stage_0.unit);
            let mut parameters = Vec::with_capacity(function.parameters.len());
            for (name, form) in &function.parameters {
                match resolve_form(&names, form) {
                    Ok(value_type) => parameters.push((name.clone(), value_type)),
                    Err(error) => stage_0.errors.push(resolution_error(&stage_0.unit, error)),
                }
            }
            match resolve_form(&names, &function.result) {
                Ok(result) => signatures.push((parameters, result)),
                Err(error) => stage_0.errors.push(resolution_error(&stage_0.unit, error)),
            }
            // A type form inside the body or measure is resolved here too,
            // so its errors are assembler errors like a signature's; check
            // resolves it again against the package scope.
            for form in body_type_forms(function) {
                if let Err(error) = resolve_form(&names, &form) {
                    stage_0.errors.push(resolution_error(&stage_0.unit, error));
                }
            }
        }
        if !stage_0.errors.is_empty() {
            return refuse(std::mem::take(&mut stage_0.errors));
        }
        if let Some(query) = &stage_0.authoring {
            stage_2
                .names
                .in_unit(
                    &stage_1.model_spellings,
                    Some(query.source().reference()),
                    exact,
                )
                .with_authoring(Some(query), &stage_0.unit)
                .settle_type_site();
        }
        // A refused object type is located at its `model` declaration.
        let mut type_spans = std::mem::take(&mut stage_1.object_spans);
        type_spans.extend(declared_type_spans.clone());
        Ok(AssemblyStage3 {
            resolved,
            source_operation_spans,
            declarations,
            declared_type_spans,
            signatures,
            type_spans,
        })
    }

    /// Stage 4 of the assembly: the admitted type environment and the unit's
    /// clause, claim, body and refinement declarations.
    fn assembly_stage_4(
        stage_0: &mut AssemblyStage0<'_>,
        stage_1: &mut AssemblyStage1,
        stage_3: &mut AssemblyStage3,
    ) -> Result<AssemblyStage4, AssemblyRefusal> {
        let AdmittedTypes { types, staged } = admit_types(
            std::mem::take(&mut stage_3.declarations),
            &stage_1.object_types,
            &stage_3.type_spans,
            stage_0.limits.environment,
            stage_0.bounds,
            stage_0.storage,
        )?;
        // SR-770 FND-006: both resolved before either refuses, so a unit
        // with a bad state clause and a bad attempt reports both in one
        // refusal (clause errors first, then attempt errors).
        let resolve = Resolve {
            source: &stage_0.source,
            source_owners: &stage_0.source_owners,
            profiles: &stage_0.selections.profiles,
            spellings: &stage_1.model_spellings,
            types: &types,
            operations: &stage_1.operations,
            selected: &stage_0.models,
            record_clauses: &stage_0.record_clauses,
            exact: Exact::new(stage_0.bounds, stage_0.storage),
        };
        // FR-380: a bound applies to the whole package, so every model holds
        // its bounds before any clause resolves the population it ranges
        // over.
        let (admitted, bound_errors) = match population_bounds(
            &stage_0.unit.population_bounds,
            &resolve,
            &stage_0.unit.state_clauses,
            &stage_0.unit.functions,
        ) {
            Ok(bounds) => (
                apply_population_bounds(std::mem::take(&mut stage_1.admitted), bounds),
                Vec::new(),
            ),
            Err(errors) => (std::mem::take(&mut stage_1.admitted), errors),
        };
        // FR-105 "Outputs": a `pre` or `post` clause's qualified operation
        // reference, `M::T::op`, from the start of the context to the end of
        // the operation name, by the clause's index.
        let operation_references: Vec<(usize, Span)> = stage_0
            .unit
            .state_clauses
            .iter()
            .enumerate()
            .filter_map(|(index, form)| {
                let operation = form.operation.as_ref()?;
                Some((
                    index,
                    Span {
                        start: form.context.span.start,
                        end: operation.span.end,
                    },
                ))
            })
            .collect();
        let predicates = predicate_names(&stage_0.unit.functions);
        let state_clauses = state_clauses(
            std::mem::take(&mut stage_0.unit.state_clauses),
            &resolve,
            &admitted,
            &predicates,
            &stage_0.execution_points,
        );
        let state_graph_claims = state_graph_claims(
            std::mem::take(&mut stage_0.unit.state_graph_claims),
            &resolve,
            &predicates,
        );
        let operation_bodies = operation_bodies(
            std::mem::take(&mut stage_0.unit.operation_bodies),
            &stage_0.unit.operation_body_sources,
            &resolve,
            &predicates,
        );
        let protocol_attempts = protocol_attempts(
            &stage_0.unit.protocols,
            &stage_0.source_owners,
            &stage_1.model_spellings,
            &types,
            &stage_1.operations,
            &admitted,
            Exact::new(stage_0.bounds, stage_0.storage),
        );
        let terminals = terminal_declarations(
            std::mem::take(&mut stage_0.unit.terminals),
            &resolve,
            &admitted,
        );
        let refinements =
            refinement_declarations(std::mem::take(&mut stage_0.unit.refinements), &resolve);
        let (
            state_clauses,
            state_graph_claims,
            protocol_attempts,
            operation_bodies,
            terminals,
            refinements,
        ) = match (
            state_clauses,
            state_graph_claims,
            protocol_attempts,
            operation_bodies,
            terminals,
            refinements,
        ) {
            (Ok(clauses), Ok(claims), Ok(attempts), Ok(bodies), Ok(terminals), Ok(refinements))
                if bound_errors.is_empty() =>
            {
                (clauses, claims, attempts, bodies, terminals, refinements)
            }
            (clauses, claims, attempts, bodies, terminals, refinements) => {
                let mut errors = bound_errors;
                for refusal in [
                    clauses.err(),
                    claims.err(),
                    attempts.err(),
                    bodies.err(),
                    terminals.err(),
                    refinements.err(),
                ]
                .into_iter()
                .flatten()
                {
                    errors.extend(refusal.into_errors());
                }
                return refuse(errors);
            }
        };
        let (operation_bodies, operation_body_sources) = operation_bodies;
        let hybrids = hybrid_declarations(std::mem::take(&mut stage_0.unit.hybrids), &resolve)?;
        let (hybrid_claims, ordinary_clauses) = hybrid_claims(
            std::mem::take(&mut stage_0.unit.temporal_clauses),
            &hybrids,
            &resolve,
        )?;
        stage_0.unit.temporal_clauses = ordinary_clauses;
        // FR-103, FR-302: the view of each selected model, with `has_body`
        // set from the bodies that resolved into it. A model no body names
        // keeps the view intake admitted, whose `has_body` is false
        // throughout, moved rather than cloned or re-indexed. This is the one
        // place the flag is held; `AdmittedModel` records keep the intake
        // value and no reader takes the flag from them. Dispatch linking
        // reads a called operation's family from these views.
        let mut selected_views = BTreeMap::new();
        for model in &stage_0.models {
            if !stage_0
                .selections
                .models
                .iter()
                .any(|selection| selection.alias == model.alias)
            {
                continue;
            }
            let bodies: BTreeSet<DeclarationKey> = operation_bodies
                .iter()
                .filter(|body| body.model == model.alias)
                .map(|body| body.key.clone())
                .collect();
            let view = if bodies.is_empty() {
                model.view.clone()
            } else {
                model.view.clone().with_operation_bodies(&bodies)
            };
            selected_views.insert(model.alias.clone(), view);
        }
        Ok(AssemblyStage4 {
            types,
            staged,
            admitted,
            operation_references,
            state_clauses,
            state_graph_claims,
            protocol_attempts,
            terminals,
            refinements,
            operation_bodies,
            operation_body_sources,
            hybrids,
            hybrid_claims,
            selected_views,
        })
    }

    /// Stage 5 of the assembly: set every package declaration field and
    /// return the assembled package.
    fn assembly_stage_5(
        stage_0: AssemblyStage0<'_>,
        stage_1: AssemblyStage1,
        stage_2: AssemblyStage2,
        stage_3: AssemblyStage3,
        stage_4: AssemblyStage4,
    ) -> Result<Self, AssemblyRefusal> {
        let AssemblyStage0 {
            bounds,
            execution_points,
            limits,
            model_meter,
            model_versions,
            models,
            package_name,
            rows,
            selections,
            source,
            source_object_identity_fields,
            source_owners,
            sources,
            storage,
            unit,
            ..
        } = stage_0;
        let AssemblyStage1 {
            function_selections,
            model_aliases,
            model_records,
            model_relationships,
            model_scalars,
            model_spellings,
            model_untyped_members,
            mut model_variant_types,
            operation_clauses,
            operations,
            qualified,
            type_invariants,
            ..
        } = stage_1;
        let AssemblyStage2 {
            enums,
            equivalences,
            names,
            quantities,
            ..
        } = stage_2;
        let AssemblyStage3 {
            mut declared_type_spans,
            resolved,
            signatures,
            source_operation_spans,
            ..
        } = stage_3;
        let AssemblyStage4 {
            admitted,
            hybrid_claims,
            hybrids,
            operation_bodies,
            operation_body_sources,
            operation_references,
            staged,
            protocol_attempts,
            refinements,
            selected_views,
            state_clauses,
            state_graph_claims,
            terminals,
            types,
            ..
        } = stage_4;
        let mut package = PackageDeclarations::new(source, package_name, limits.identity);
        package.source_object_identity_fields = source_object_identity_fields;
        package.integer_division = super::resolve_integer_division(&selections.profiles, None)
            .map_err(|refusal| {
                AssemblyRefusal::one(AssemblyError {
                    span: refusal.identity_span,
                    cause: AssemblyCause::Profile(refusal),
                })
            })?;
        package.decimal_literal_limits = limits.decimal_literal;
        package.sources = sources;
        package.source_owners = source_owners;
        package.execution_point_keys = execution_points.keys().cloned().collect();
        // The names table holds the admitted runtime projection and any
        // compound units formed by aliases. Other types contribute only
        // units absent from that authoritative table.
        let mut type_units = names.unit_table.into_inner();
        type_units.append(
            types
                .units()
                .checked_copy(bounds, storage)
                .map_err(|stop| stopped(Span { start: 0, end: 0 }, stop))?,
        );
        package.types = types.with_units(type_units);
        package.operations = operations;
        package.operation_clauses = operation_clauses;
        package.type_invariants = type_invariants;
        package.models = admitted;
        package.model_spellings = model_spellings;
        package.model_inputs = Some((models, model_versions, model_meter));
        package.selected_rows = rows;
        package.staged_types = staged;
        package.model_type_aliases = model_aliases.into_iter().collect();
        package.unit_alias_names = unit
            .aliases
            .iter()
            .map(|alias| alias.name.name.clone())
            .collect();
        package.aliases = unit
            .aliases
            .iter()
            .zip(resolved)
            .filter_map(|(alias, value_type)| Some((alias.name.name.clone(), value_type?)))
            // A model scalar or alias is named by its resolved type; no
            // additional declaration identity is minted here.
            .chain(model_scalars)
            .collect();
        package.alias_names = selections
            .profiles
            .iter()
            .map(|profile| (profile.selection.alias.clone(), AliasKind::Profile))
            .chain(
                selections
                    .models
                    .iter()
                    .map(|model| (model.alias.clone(), AliasKind::Model)),
            )
            .collect();
        package.native_names = unit
            .dimensions
            .iter()
            .map(|dimension| dimension.name.name.clone())
            .chain(unit.units.iter().map(|quantity| quantity.name.name.clone()))
            .collect();
        for (index, signature) in signatures.into_iter().enumerate() {
            package.resolved_signatures.insert(index, signature);
        }
        package.enums = enums;
        model_variant_types.sort_by_key(VariantTypeDeclaration::key);
        package.variant_types = model_variant_types;
        if let Some(quantities) = quantities {
            package.units = quantities.graph;
            package.nominal_spans = quantities.spans;
        }
        for (index, equivalence) in equivalences.iter().enumerate() {
            package
                .nominal_spans
                .insert(equivalence.key.clone(), equivalence.span);
            if let Ok(source) = RawSourceRef::new(
                equivalence.owner.authority().to_owned(),
                equivalence.owner.identity().to_owned(),
            ) {
                package
                    .source_owners
                    .insert(super::lowering::equivalence_origin(index), source);
            }
        }
        package.dimension_equivalences = equivalences;
        package.functions = unit.functions;
        package.function_sources = package
            .functions
            .iter()
            .enumerate()
            .map(|(index, function)| {
                (
                    index,
                    Some(
                        package
                            .source_owners
                            .get(&function.name)
                            .cloned()
                            .unwrap_or_else(|| package.source.clone()),
                    ),
                )
            })
            .collect();
        package.function_selections = function_selections;
        declared_type_spans.extend(state_clauses.iter().enumerate().map(|(index, clause)| {
            (
                super::lowering::state_clause_name_site(index),
                clause.name_span,
            )
        }));
        package.state_clauses = state_clauses;
        package.state_graph_claims = state_graph_claims;
        package.terminals = terminals;
        package.refinements = refinements;
        package.hybrids = hybrids;
        package.hybrid_claims = hybrid_claims;
        package.operation_bodies = operation_bodies;
        package.operation_body_sources = operation_body_sources;
        package.selected_views = selected_views;
        // FR-092: a protocol's node is declared at the protocol's name.
        declared_type_spans.extend(unit.protocols.iter().map(|protocol| {
            (
                super::lowering::declaration_origin(&protocol.name.name),
                protocol.name.span,
            )
        }));
        // FR-105-AC-11: a frame's generated occurrence uses the qualified
        // operation reference in a protocol attempt, while the attempt's
        // other occurrences remain rooted at its declared name.
        for (protocol_index, protocol) in unit.protocols.iter().enumerate() {
            for (attempt_index, attempt) in protocol.attempts.iter().enumerate() {
                declared_type_spans.insert(
                    super::lowering::protocol_attempt_operation_site(protocol_index, attempt_index),
                    Span {
                        start: attempt.context.span.start,
                        end: attempt.operation.span.end,
                    },
                );
            }
        }
        // FR-105: a clause's frame `generated` occurrence is located at the
        // clause's operation reference.
        declared_type_spans.extend(
            operation_references
                .into_iter()
                .map(|(index, span)| (super::lowering::state_operation_site(index), span)),
        );
        // FR-337: a temporal clause's nodes are located at its own sites:
        // its name, its `over` parameter's name, each formula node's span,
        // each written fairness constraint's span, and each `holds`
        // condition's expression tree.
        let mut declared_site_spans = BTreeMap::new();
        for (index, clause) in unit.temporal_clauses.iter().enumerate() {
            use super::lowering::{temporal_site, TemporalSite};
            let form = &clause.form;
            let temporal_owner = package.source_owners.get(&form.name.name).cloned();
            let mut temporal_sites = vec![TemporalSite::Claim, TemporalSite::Over];
            if let fsl_forms::ActivationForm::Each { when, .. } = &form.activation {
                temporal_sites.push(TemporalSite::Trigger);
                if when.is_some() {
                    temporal_sites.push(TemporalSite::Guard);
                }
            }
            for (capture, _) in form.captures.iter().enumerate() {
                temporal_sites.push(TemporalSite::Capture(capture));
                temporal_sites.push(TemporalSite::CaptureValue(capture));
            }
            for (id, node) in form.formula.iter() {
                temporal_sites.push(TemporalSite::Node(id.index()));
                match node {
                    fsl_forms::TemporalNodeForm::Holds { .. } => {
                        temporal_sites.push(TemporalSite::Condition(id.index()));
                    }
                    fsl_forms::TemporalNodeForm::AggregateAtom(atom) => {
                        temporal_sites.extend(
                            aggregate_parts(atom)
                                .map(|(part, _)| TemporalSite::Aggregate(id.index(), part)),
                        );
                    }
                    fsl_forms::TemporalNodeForm::Operator(operator) => {
                        if operator.interval.is_some() {
                            temporal_sites.push(TemporalSite::Interval(id.index()));
                        }
                    }
                    fsl_forms::TemporalNodeForm::Constant { .. } => {}
                }
            }
            temporal_sites.extend((0..form.fairness.len()).map(TemporalSite::Fairness));
            if let Some(owner) = temporal_owner {
                for site in temporal_sites {
                    package
                        .source_owners
                        .insert(temporal_site(index, site), owner.clone());
                }
            }
            declared_type_spans.insert(temporal_site(index, TemporalSite::Claim), form.name.span);
            declared_type_spans.insert(
                temporal_site(index, TemporalSite::Over),
                form.over.name.span,
            );
            if let fsl_forms::ActivationForm::Each { parameter, when } = &form.activation {
                declared_type_spans.insert(
                    temporal_site(index, TemporalSite::Trigger),
                    parameter.name.span,
                );
                if let Some(when) = when {
                    declared_site_spans.insert(
                        temporal_site(index, TemporalSite::Guard),
                        when.spans.clone(),
                    );
                }
            }
            for (capture, written) in form.captures.iter().enumerate() {
                declared_type_spans.insert(
                    temporal_site(index, TemporalSite::Capture(capture)),
                    written.parameter.name.span,
                );
                declared_site_spans.insert(
                    temporal_site(index, TemporalSite::CaptureValue(capture)),
                    written.value.spans.clone(),
                );
            }
            for (id, node) in form.formula.iter() {
                let span = match node {
                    fsl_forms::TemporalNodeForm::Constant { span, .. } => *span,
                    fsl_forms::TemporalNodeForm::Holds { condition, span } => {
                        declared_site_spans.insert(
                            temporal_site(index, TemporalSite::Condition(id.index())),
                            condition.spans.clone(),
                        );
                        *span
                    }
                    fsl_forms::TemporalNodeForm::Operator(operator) => {
                        if let Some(interval) = &operator.interval {
                            declared_type_spans.insert(
                                temporal_site(index, TemporalSite::Interval(id.index())),
                                interval.span(),
                            );
                        }
                        operator.span
                    }
                    fsl_forms::TemporalNodeForm::AggregateAtom(atom) => {
                        for (part, expression) in aggregate_parts(atom) {
                            declared_site_spans.insert(
                                temporal_site(index, TemporalSite::Aggregate(id.index(), part)),
                                expression.spans.clone(),
                            );
                        }
                        atom.span
                    }
                };
                declared_type_spans
                    .insert(temporal_site(index, TemporalSite::Node(id.index())), span);
            }
            for (constraint, written) in form.fairness.iter().enumerate() {
                declared_type_spans.insert(
                    temporal_site(index, TemporalSite::Fairness(constraint)),
                    written.span,
                );
            }
        }
        // FR-487: a `hyper` clause over `behaviours` locates each `holds`
        // atom at its condition's expression tree and each `match` conjunct
        // (a conjunct refuses at its own span), indexed as the family checks them.
        let mut behaviours = 0;
        for declaration in &unit.hyper_clauses {
            let super::hyper_clause::HyperDeclaration::Behaviours(form) = declaration else {
                continue;
            };
            use super::hyper_clause::lowering::{hyper_site, Site};
            declared_type_spans.insert(hyper_site(behaviours, Site::Claim), form.name.span);
            declared_type_spans.insert(hyper_site(behaviours, Site::Body), form.span);
            for (id, node) in form.body.iter() {
                let span = match node {
                    fsl_forms::TemporalNodeForm::Constant { span, .. } => *span,
                    fsl_forms::TemporalNodeForm::Holds { condition, span } => {
                        declared_site_spans.insert(
                            hyper_site(behaviours, Site::Atom(id.index())),
                            condition.spans.clone(),
                        );
                        *span
                    }
                    fsl_forms::TemporalNodeForm::Operator(operator) => {
                        if let Some(interval) = &operator.interval {
                            declared_type_spans.insert(
                                hyper_site(behaviours, Site::Interval(id.index())),
                                interval.span(),
                            );
                        }
                        operator.span
                    }
                    fsl_forms::TemporalNodeForm::AggregateAtom(atom) => atom.span,
                };
                declared_type_spans.insert(hyper_site(behaviours, Site::Node(id.index())), span);
            }
            let (universal_trees, existential_trees) = super::hyper_clause::conjunct_trees(form);
            for (k, tree) in universal_trees.into_iter().enumerate() {
                declared_site_spans.insert(hyper_site(behaviours, Site::Universal(k)), tree);
            }
            for (k, tree) in existential_trees.into_iter().enumerate() {
                declared_site_spans.insert(hyper_site(behaviours, Site::Existential(k)), tree);
            }
            let (universal, existential) = super::hyper_clause::conjunct_spans(form);
            for (k, span) in universal.into_iter().enumerate() {
                declared_type_spans.insert(hyper_site(behaviours, Site::Universal(k)), span);
            }
            for (k, span) in existential.into_iter().enumerate() {
                declared_type_spans.insert(hyper_site(behaviours, Site::Existential(k)), span);
            }
            behaviours += 1;
        }
        // FR-447: a hybrid model's nodes are located at its declared name,
        // each mode's clause and each transition's clause; a hybrid claim's
        // nodes at its declared name and its `over` parameter's name.
        for (model, declaration) in package.hybrids.iter().enumerate() {
            use super::lowering::{hybrid_site, HybridSite};
            let form = &declaration.form;
            declared_type_spans.insert(hybrid_site(HybridSite::Model(model)), form.name.span);
            for (mode, written) in form.modes.iter().enumerate() {
                declared_type_spans
                    .insert(hybrid_site(HybridSite::Mode(model, mode)), written.span);
                for (transition, clause) in written.transitions.iter().enumerate() {
                    declared_type_spans.insert(
                        hybrid_site(HybridSite::Transition(model, mode, transition)),
                        clause.span,
                    );
                }
            }
        }
        for (claim, declaration) in package.hybrid_claims.iter().enumerate() {
            use super::lowering::{hybrid_site, HybridSite};
            let form = &declaration.form;
            declared_type_spans.insert(hybrid_site(HybridSite::Claim(claim)), form.name.span);
            declared_type_spans.insert(hybrid_site(HybridSite::Over(claim)), form.over.name.span);
            for (id, node) in form.formula.iter() {
                if let fsl_forms::TemporalNodeForm::Operator(operator) = node {
                    if let Some(interval) = &operator.interval {
                        declared_type_spans.insert(
                            hybrid_site(HybridSite::Operator(claim, id.index())),
                            operator.span,
                        );
                        declared_type_spans.insert(
                            hybrid_site(HybridSite::Interval(claim, id.index())),
                            interval.span(),
                        );
                    }
                }
            }
        }
        // FR-410: a state-graph claim's nodes are located at its declared
        // name, its `over` parameter's name and each predicate's expression
        // tree; the constant `true` an omitted `from` stands for is located
        // at the claim.
        for (index, declaration) in package.state_graph_claims.iter().enumerate() {
            use super::state_graph_claim::{state_graph_site, Site};
            let form = &declaration.form;
            declared_type_spans.insert(state_graph_site(index, Site::Claim), form.name.span);
            if let Some(over) = &form.over {
                declared_type_spans.insert(state_graph_site(index, Site::Over), over.name.span);
            }
            declared_type_spans.insert(state_graph_site(index, Site::From), form.span);
            for (role, predicate) in super::state_graph_claim::predicates(&form.kind) {
                if let Some(operand) = predicate.operands.first() {
                    declared_site_spans.insert(
                        super::state_graph_claim::state_graph_predicate_site(index, role),
                        operand.spans.clone(),
                    );
                }
            }
        }
        // FR-185: each random parameter's support values and each reward's
        // expression are located at their own sites.
        declared_site_spans.extend(super::probabilistic::site_spans(&unit.probabilistic));
        // FR-354: each clause value of an extension form is located at its
        // own site.
        for (index, form) in unit.extensions.iter().enumerate() {
            for (clause, written) in form.clauses.iter().enumerate() {
                declared_site_spans.insert(
                    super::extension::extension_clause_site(index, clause),
                    written.value.spans.clone(),
                );
            }
        }
        package.declared_site_spans = declared_site_spans;
        package.source_operation_spans = source_operation_spans;
        // FR-381: a template's operation anchor occurrence is recorded at
        // the template's name.
        declared_type_spans.extend(unit.protocols.iter().flat_map(|protocol| {
            protocol.compensations.iter().map(|template| {
                (
                    super::lowering::compensation_origin(&protocol.name.name, &template.name.name),
                    template.name.span,
                )
            })
        }));
        // FR-110: the header profile that selects the protocol clause family's
        // profile is the package's `protocol_profile` (ADR-011 §2.4).
        if let Some(definition) = selections
            .profiles
            .iter()
            .find_map(|profile| super::profile::protocol_profile(&profile.selection.identity))
        {
            package.protocol_profile = Some(definition);
        }
        package.header_layers = selections
            .profiles
            .iter()
            .filter_map(|profile| HeaderLayer::from_identity(&profile.selection.identity))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        package.protocols = unit.protocols;
        package.temporal_clauses = unit.temporal_clauses;
        package.timed_forms = unit.timed;
        package.clock_reading = unit.clock_reading;
        package.task_set_forms = unit.task_sets;
        package.verification_plans = unit.verification_plans;
        package.synthesis_forms = unit.syntheses;
        // FR-451: a declaration is located under its own spaced name.
        declared_type_spans.extend(unit.abstractions.iter().map(|abstraction| {
            (
                super::abstraction::declaration_origin(&abstraction.name.name),
                abstraction.name.span,
            )
        }));
        declared_type_spans.extend(unit.abstractions.iter().flat_map(|abstraction| {
            abstraction
                .bindings
                .iter()
                .enumerate()
                .filter_map(move |(ordinal, binding)| {
                    let fsl_forms::AbstractionBindingForm::Frame(frame) = binding else {
                        return None;
                    };
                    Some((
                        super::abstraction::frame_binding_origin(&abstraction.name.name, ordinal),
                        frame.span,
                    ))
                })
        }));
        package.abstractions = unit.abstractions;
        declared_type_spans.extend(unit.guarantees.iter().map(|guarantee| {
            (
                super::guarantee::declaration_origin(&guarantee.name.name),
                guarantee.name.span,
            )
        }));
        package.guarantees = unit.guarantees;
        declared_type_spans.extend(unit.inductions.iter().map(|induction| {
            (
                super::induction::declaration_origin(&induction.name.name),
                induction.name.span,
            )
        }));
        package.inductions = unit.inductions;
        declared_type_spans.extend(unit.compositions.iter().map(|composition| {
            (
                super::composition::declaration_origin(&composition.name.name),
                composition.span,
            )
        }));
        package.compositions = unit.compositions;
        // FR-354: a form is located under its own spaced name.
        declared_type_spans.extend(
            unit.extensions
                .iter()
                .enumerate()
                .map(|(index, form)| (super::extension::extension_site(index), form.span)),
        );
        package.extension_forms = unit.extensions;
        package.hyper_clauses = unit.hyper_clauses;
        package.probabilistic = unit.probabilistic;
        package.profile_selections = selections.profiles.clone();
        package.temporal_selections = selections
            .profiles
            .iter()
            .map(|profile| super::temporal_clause::TemporalSelection {
                profile: crate::check::temporal_profile_from_identity(&profile.selection.identity),
                identity: profile.selection.identity.clone(),
                alias: profile.selection.alias.clone(),
                span: profile.span,
            })
            .collect();
        package.protocol_attempts = protocol_attempts;
        package.declared_type_spans = declared_type_spans;
        package.model_records = model_records;
        package.relationships = Relationships::new(model_relationships);
        package.untyped_members = model_untyped_members;
        package.imports = qualified;
        Ok(package)
    }
}

/// What the assembler resolves a unit's state clauses and operation bodies
/// against: its profile selections, the object types and variant types the
/// admitted models declare, the type environment and operation table built
/// over them, and the selected models.
#[derive(Clone, Copy)]
struct Resolve<'a> {
    source: &'a RawSourceRef,
    source_owners: &'a BTreeMap<String, RawSourceRef>,
    profiles: &'a [fsl_foundation::selection::AuthoredProfileSelection],
    /// The package-owned type names each unit's model aliases spell.
    spellings: &'a ModelSpellings,
    types: &'a TypeEnvironment,
    operations: &'a OperationTable,
    selected: &'a [SelectedModel],
    /// The unit clauses a record's fence authored, by name (FR-355).
    record_clauses: &'a BTreeMap<String, DeclarationKey>,
    exact: Exact<'a>,
}

/// FR-104 "Resolution": each state clause's `using` alias resolved to one
/// of the unit's profile selections, as a function's is (FR-091); its
/// context `M::T` to an object type of an admitted domain package; a `pre`
/// or `post` clause's operation to one of `M::T`'s effective view (FR-103);
/// and the population its extent names, which must be exactly one for its
/// context type and for the type declaring its operation. Each unresolved
/// name refuses at its span, the ambiguous population at the clause's
/// context.
#[implements("FSpec-FR-322-AC-267")]
fn state_clauses(
    forms: Vec<StateClauseForm>,
    resolve: &Resolve<'_>,
    models: &[AdmittedModel],
    predicates: &BTreeSet<&str>,
    execution_points: &BTreeMap<String, crate::value::member::AcceptedPoint>,
) -> Result<Vec<StateClauseDeclaration>, AssemblyRefusal> {
    let Resolve {
        source,
        source_owners,
        profiles,
        spellings,
        types,
        operations,
        selected,
        record_clauses,
        exact,
    } = *resolve;
    let selects_model = model_gate::selects_model(profiles);
    let mut errors = Vec::new();
    let mut clauses = Vec::with_capacity(forms.len());
    for (index, form) in forms.into_iter().enumerate() {
        let error = |cause, span| AssemblyError { cause, span };
        let selection = profiles
            .iter()
            .find(|profile| profile.selection.alias == form.profile.alias)
            .cloned();
        match &selection {
            None => errors.push(error(
                AssemblyCause::UndeclaredAlias {
                    alias: form.profile.alias.clone(),
                },
                form.profile.span,
            )),
            // FR-110 "Layer selection".
            Some(selection) => {
                if let Some(layer) = HeaderLayer::from_identity(&selection.selection.identity) {
                    errors.extend(
                        LayerAdmission::new(layer, predicates, selects_model).state_clause(&form),
                    );
                }
            }
        }
        let context = spellings.object_type(source_owners.get(&form.name.name), &form.context.name);
        let Some(context) = context else {
            let cause = if spellings.is_model_alias(&form.context.name) {
                AssemblyCause::SourceObject(SourceObjectFault::ModelAliasAsType {
                    alias: form.context.name.clone(),
                })
            } else {
                AssemblyCause::UnresolvedTypeName {
                    name: form.context.name.clone(),
                }
            };
            errors.push(error(cause, form.context.span));
            continue;
        };
        let mut operation_key = None;
        let operation = match &form.operation {
            None => None,
            Some(operation) => match operations
                .resolve(
                    types,
                    context.clone(),
                    &operation.name,
                    exact.bounds(),
                    exact.storage(),
                )
                .map_err(|stop| stopped(operation.span, stop))?
            {
                OperationLookup::Declared {
                    declaring,
                    operation: declaration,
                } => {
                    // FR-302: the key of the declaring operation joins the
                    // clause to the body and the model record.
                    let alias = super::source_model::alias_of(&form.context.name);
                    operation_key =
                        operation_key_of(selected, alias, declaring.clone(), declaration.name());
                    if operation_key.is_none() {
                        errors.push(error(
                            AssemblyCause::ModelType {
                                alias: alias.to_owned(),
                                node: operation.name.clone(),
                            },
                            operation.span,
                        ));
                        continue;
                    }
                    let declaration =
                        declaration_copy::operation(declaration, exact.bounds(), exact.storage())
                            .map_err(|stop| stopped(operation.span, stop))?;
                    Some(construct::clause_operation(declaring, declaration))
                }
                OperationLookup::Missing => {
                    errors.push(error(
                        AssemblyCause::UnresolvedOperation {
                            context: form.context.name.clone(),
                            operation: operation.name.clone(),
                        },
                        operation.span,
                    ));
                    continue;
                }
                OperationLookup::Ambiguous(_) => {
                    errors.push(error(
                        AssemblyCause::AmbiguousOperation {
                            context: form.context.name.clone(),
                            operation: operation.name.clone(),
                        },
                        operation.span,
                    ));
                    continue;
                }
            },
        };
        let ambiguous = |populations| {
            error(
                AssemblyCause::AmbiguousPopulation {
                    context: form.context.name.clone(),
                    populations,
                },
                form.context.span,
            )
        };
        let context_population = match population_of(models, context.clone(), types, exact)
            .map_err(|stop| stopped(form.context.span, stop))?
        {
            Ok(domain) => domain,
            Err(populations) => {
                errors.push(ambiguous(populations));
                continue;
            }
        };
        // The type declaring the operation shares the context's population
        // when it is the context type itself; only a distinct declaring
        // type (an inherited operation) needs its own resolution.
        let frame_population = match &operation {
            None => None,
            Some(operation) if operation.declaring() == &context => context_population.clone(),
            Some(operation) => {
                match population_of(models, operation.declaring().clone(), types, exact)
                    .map_err(|stop| stopped(form.context.span, stop))?
                {
                    Ok(domain) => domain,
                    Err(populations) => {
                        errors.push(ambiguous(populations));
                        continue;
                    }
                }
            }
        };
        let Some(selection) = selection else {
            continue;
        };
        let source_owner = source_owners
            .get(&format!("state_clause:{index}"))
            .cloned()
            .unwrap_or_else(|| source.clone());
        let name = form.name.name;
        let execution_point = execution_points.get(&name).cloned();
        let record_owner = record_clauses.get(&name).cloned();
        clauses.push(StateClauseDeclaration {
            record_owner,
            kind: form.kind,
            authored_operation: form
                .operation
                .as_ref()
                .map(|operation| format!("{}::{}", form.context.name, operation.name)),
            name,
            source_owner: Some(source_owner),
            name_span: form.name.span,
            selection,
            context,
            operation,
            operation_key,
            execution_point,
            context_population,
            frame_population,
            body: form.body,
            spans: form.spans,
            presence_places: Vec::new(),
            presence_only_postcondition: false,
        });
    }
    if errors.is_empty() {
        Ok(clauses)
    } else {
        refuse(errors)
    }
}

/// FR-135: each `refinement` declaration's `using` alias resolved to one of
/// the unit's profile selections. The model aliases and every row resolve at
/// S3, where the models' declarations are checked.
fn refinement_declarations(
    forms: Vec<fsl_forms::RefinementForm>,
    resolve: &Resolve<'_>,
) -> Result<Vec<super::RefinementDeclaration>, AssemblyRefusal> {
    let mut errors = Vec::new();
    let mut declarations = Vec::with_capacity(forms.len());
    for form in forms {
        let selection = resolve
            .profiles
            .iter()
            .find(|profile| profile.selection.alias == form.profile.alias)
            .cloned();
        match selection {
            Some(selection) => declarations.push(super::RefinementDeclaration { form, selection }),
            None => errors.push(AssemblyError {
                cause: AssemblyCause::UndeclaredAlias {
                    alias: form.profile.alias.clone(),
                },
                span: form.profile.span,
            }),
        }
    }
    if errors.is_empty() {
        Ok(declarations)
    } else {
        refuse(errors)
    }
}

/// FR-447: each `hybrid` declaration's `using` alias resolved to one of the
/// unit's profile selections, as every native declaration's is.
fn hybrid_declarations(
    forms: Vec<fsl_forms::HybridForm>,
    resolve: &Resolve<'_>,
) -> Result<Vec<super::HybridDeclaration>, AssemblyRefusal> {
    let mut errors = Vec::new();
    let mut declarations = Vec::with_capacity(forms.len());
    for form in forms {
        let selection = resolve
            .profiles
            .iter()
            .find(|profile| profile.selection.alias == form.profile.alias)
            .cloned();
        match selection {
            Some(selection) => declarations.push(super::HybridDeclaration { form, selection }),
            None => errors.push(AssemblyError {
                cause: AssemblyCause::UndeclaredAlias {
                    alias: form.profile.alias.clone(),
                },
                span: form.profile.span,
            }),
        }
    }
    if errors.is_empty() {
        Ok(declarations)
    } else {
        refuse(errors)
    }
}

/// FR-447: the `temporal` clauses whose `over` parameter is typed by one of
/// the unit's hybrid declarations are hybrid claims, checked in place of the
/// model-subject rules; each has its `using` alias resolved to one of the
/// unit's profile selections. Every other clause is returned unchanged.
fn hybrid_claims(
    clauses: Vec<super::temporal_clause::TemporalDeclaration>,
    hybrids: &[super::HybridDeclaration],
    resolve: &Resolve<'_>,
) -> Result<
    (
        Vec<super::HybridClaimDeclaration>,
        Vec<super::temporal_clause::TemporalDeclaration>,
    ),
    AssemblyRefusal,
> {
    let mut errors = Vec::new();
    let mut claims = Vec::new();
    let mut ordinary = Vec::new();
    for clause in clauses {
        let over_hybrid = matches!(
            &clause.form.over.value_type.head,
            TypeFormHead::Name(name)
                if hybrids.iter().any(|hybrid| hybrid.form.name.name == name.name)
        );
        if !over_hybrid {
            ordinary.push(clause);
            continue;
        }
        let selection = resolve
            .profiles
            .iter()
            .find(|profile| profile.selection.alias == clause.form.profile.alias)
            .cloned();
        match selection {
            Some(selection) => claims.push(super::HybridClaimDeclaration {
                form: clause.form,
                span: clause.span,
                selection,
            }),
            None => errors.push(AssemblyError {
                cause: AssemblyCause::UndeclaredAlias {
                    alias: clause.form.profile.alias.clone(),
                },
                span: clause.form.profile.span,
            }),
        }
    }
    if errors.is_empty() {
        Ok((claims, ordinary))
    } else {
        refuse(errors)
    }
}

/// FR-165 "Forms": each state-graph claim's `using` alias resolved to one of
/// the unit's profile selections and its `over` type to an object type of an
/// admitted domain package. The claim names no context population, so any
/// number of populations may overlap the type, and a request's universes
/// instantiate it (FR-125). A predicate form outside the selected layer's
/// admitted set refuses as a state clause body's does (FR-110).
#[implements("FR-165-AC-8")]
fn state_graph_claims(
    forms: Vec<fsl_forms::StateGraphClaimForm>,
    resolve: &Resolve<'_>,
    predicates: &BTreeSet<&str>,
) -> Result<Vec<StateGraphDeclaration>, AssemblyRefusal> {
    let Resolve {
        source_owners,
        profiles,
        spellings,
        ..
    } = *resolve;
    let mut errors = Vec::new();
    let selects_model = model_gate::selects_model(profiles);
    let mut claims = Vec::with_capacity(forms.len());
    let mut names: BTreeMap<String, Span> = BTreeMap::new();
    for form in forms {
        let error = |cause, span| AssemblyError { cause, span };
        if let Some(first) = names.get(&form.name.name) {
            errors.push(error(
                AssemblyCause::DuplicateStateGraphClaim {
                    name: form.name.name.clone(),
                    first: *first,
                },
                form.name.span,
            ));
            continue;
        }
        names.insert(form.name.name.clone(), form.name.span);
        let selection = profiles
            .iter()
            .find(|profile| profile.selection.alias == form.profile.alias)
            .cloned();
        match &selection {
            None => errors.push(error(
                AssemblyCause::UndeclaredAlias {
                    alias: form.profile.alias.clone(),
                },
                form.profile.span,
            )),
            Some(selection) => {
                if let Some(layer) = HeaderLayer::from_identity(&selection.selection.identity) {
                    errors.extend(
                        LayerAdmission::new(layer, predicates, selects_model)
                            .state_graph_claim(&form),
                    );
                }
            }
        }
        let context = match &form.over {
            None => None,
            Some(over_parameter) => {
                let over = &over_parameter.value_type;
                let TypeFormHead::Name(name) = &over.head else {
                    errors.push(error(
                        AssemblyCause::OverNotObjectType {
                            claim: form.name.name.clone(),
                        },
                        over.span,
                    ));
                    continue;
                };
                let Some(context) =
                    spellings.object_type(source_owners.get(&form.name.name), &name.name)
                else {
                    errors.push(error(
                        AssemblyCause::UnresolvedTypeName {
                            name: name.name.clone(),
                        },
                        over.span,
                    ));
                    continue;
                };
                Some(context)
            }
        };
        let Some(selection) = selection else {
            continue;
        };
        claims.push(StateGraphDeclaration {
            index: claims.len(),
            form,
            selection,
            context,
        });
    }
    if errors.is_empty() {
        Ok(claims)
    } else {
        refuse(errors)
    }
}

/// FR-124: each `terminal` declaration resolved. Its `using` alias must name
/// one of the unit's profile selections and its `on` alias a `model`
/// declaration of the unit; a second declaration for one alias refuses at
/// itself, naming every declaration of the alias. A `when` predicate's
/// `self` is the one object type the model's populations range over.
#[implements("FR-480-AC-22")]
fn terminal_declarations(
    forms: Vec<TerminalDeclarationForm>,
    resolve: &Resolve<'_>,
    models: &[AdmittedModel],
) -> Result<Vec<TerminalClauseDeclaration>, AssemblyRefusal> {
    let Resolve {
        source_owners,
        profiles,
        spellings,
        types,
        exact,
        ..
    } = *resolve;
    let mut errors = Vec::new();
    let mut declarations = Vec::with_capacity(forms.len());
    for (index, form) in forms.iter().enumerate() {
        let error = |cause, span| AssemblyError { cause, span };
        let selection = profiles
            .iter()
            .find(|profile| profile.selection.alias == form.profile.alias)
            .cloned();
        if selection.is_none() {
            errors.push(error(
                AssemblyCause::UndeclaredAlias {
                    alias: form.profile.alias.clone(),
                },
                form.profile.span,
            ));
        }
        // The model the declaration's own unit binds the alias to (FR-480
        // "Selections and imports").
        let alias = form.model.name.as_str();
        let package = spellings.selection(source_owners.get(&form.name.name), alias);
        let Some(model) = models
            .iter()
            .find(|model| model.alias() == Some(alias) && Some(model.selection()) == package)
        else {
            errors.push(error(
                AssemblyCause::UnresolvedTerminalModel {
                    alias: alias.to_owned(),
                },
                form.model.span,
            ));
            continue;
        };
        // Two units may bind one alias to two packages, so a second
        // declaration is one for the same alias on the same package
        // (FR-480-AC-22).
        let same_model = |other: &TerminalDeclarationForm| {
            other.model.name == form.model.name
                && spellings
                    .selection(source_owners.get(&other.name.name), &other.model.name)
                    .map(|other| &other.identity)
                    == package.map(|package| &package.identity)
        };
        let spans: Vec<Span> = forms
            .iter()
            .filter(|other| same_model(other))
            .map(|other| other.span)
            .collect();
        if forms.iter().take(index).any(same_model) {
            errors.push(error(
                AssemblyCause::AmbiguousTerminal {
                    model: alias.to_owned(),
                    spans,
                },
                form.span,
            ));
            continue;
        }
        let kind = match &form.kind {
            TerminalDeclarationKind::Any => TerminalClauseKind::Any,
            TerminalDeclarationKind::When(predicate) => {
                let objects: BTreeSet<EffectiveId> = model
                    .named_populations()
                    .flat_map(|population| population.members)
                    .collect();
                let objects: Vec<_> = objects.into_iter().collect();
                let self_span = predicate
                    .expression
                    .iter()
                    .find(|node| matches!(node.node(), ExprNode::SelfRef))
                    .and_then(|node| {
                        predicate
                            .spans
                            .of_nodes(&predicate.expression)?
                            .get(node.id().index())
                            .copied()
                    });
                let context = match (self_span, objects.as_slice()) {
                    (Some(_), [_]) => objects.first().cloned(),
                    (Some(span), _) => {
                        errors.push(error(
                            AssemblyCause::UnresolvedTerminalState {
                                model: alias.to_owned(),
                            },
                            span,
                        ));
                        continue;
                    }
                    (None, _) => None,
                };
                let population = match context
                    .as_ref()
                    .map(|context| population_of(models, context.clone(), types, exact))
                    .transpose()
                    .map_err(|stop| stopped(self_span.unwrap_or(form.model.span), stop))?
                    .transpose()
                {
                    Ok(domain) => domain.flatten(),
                    Err(populations) => {
                        errors.push(error(
                            AssemblyCause::AmbiguousPopulation {
                                context: alias.to_owned(),
                                populations,
                            },
                            self_span.unwrap_or(form.model.span),
                        ));
                        continue;
                    }
                };
                TerminalClauseKind::When {
                    predicate: Box::new(predicate.clone()),
                    context,
                    population,
                }
            }
        };
        let Some(selection) = selection else {
            continue;
        };
        declarations.push(TerminalClauseDeclaration {
            name: form.name.name.clone(),
            model: alias.to_owned(),
            package: model.selection().identity.clone(),
            selection,
            span: form.span,
            kind,
        });
    }
    if errors.is_empty() {
        Ok(declarations)
    } else {
        refuse(errors)
    }
}

/// The authored bound of each bounded population, by `model` alias and the
/// identity of the package it binds, and then the population's declaration
/// key (FR-380).
type PopulationBounds = BTreeMap<(String, String), BTreeMap<DeclarationKey, AuthoredBound>>;

/// FR-380 "The declaration": each `bound` declaration resolved. Its alias
/// must name a `model` declaration of the unit and its population a
/// population declaration of that model's domain package; its maximum must
/// fit a `u64`, as FR-333 requires of a `Population<T>[N]`. A label another
/// bound, clause or function of the package uses, and two bounds naming one
/// population, each refuse at every declaration involved. The result does
/// not depend on the order of the declarations.
fn population_bounds(
    forms: &[PopulationBoundForm],
    resolve: &Resolve<'_>,
    clauses: &[StateClauseForm],
    functions: &[FunctionDeclaration],
) -> Result<PopulationBounds, Vec<AssemblyError>> {
    let Resolve {
        source_owners,
        spellings,
        selected,
        ..
    } = *resolve;
    let mut errors = Vec::new();
    // Every declaration involved in an ambiguity, by what it shares.
    let mut ambiguous: Vec<(String, Vec<Span>)> = Vec::new();

    // A label names one declaration of the package.
    let mut labels: BTreeMap<&str, (Vec<Span>, bool)> = BTreeMap::new();
    for form in forms {
        let (spans, _) = labels.entry(form.label.name.as_str()).or_default();
        spans.push(form.label.span);
    }
    for (name, span) in
        clauses
            .iter()
            .map(|clause| (clause.name.name.as_str(), clause.name.span))
            .chain(functions.iter().filter_map(|function| {
                Some((function.name.as_str(), function.spans()?.declaration))
            }))
    {
        if let Some((spans, shared)) = labels.get_mut(name) {
            spans.push(span);
            *shared = true;
        }
    }
    for (name, (spans, shared)) in labels {
        if shared || spans.len() > 1 {
            ambiguous.push((name.to_owned(), spans));
        }
    }

    // A bound resolves to a population of its model, once.
    let mut bounds = PopulationBounds::new();
    let mut named: BTreeMap<(&str, DeclarationKey), Vec<Span>> = BTreeMap::new();
    for form in forms {
        let unresolved = |name: &DeclaredName| AssemblyError {
            cause: AssemblyCause::UnresolvedPopulationBound {
                name: name.name.clone(),
            },
            span: name.span,
        };
        // The model the bound's own unit binds the alias to (FR-480
        // "Selections and imports").
        // A one-segment name is a source population.
        let alias = form
            .model
            .as_ref()
            .map_or(super::source_model::ALIAS, |model| model.name.as_str());
        let package = spellings.selection(source_owners.get(&form.label.name), alias);
        let Some(model) = selected.iter().find(|model| {
            model.alias == alias && Some(&model.view.domain_package().model_selection) == package
        }) else {
            errors.push(unresolved(form.model.as_ref().unwrap_or(&form.population)));
            continue;
        };
        let population =
            model
                .view
                .domain_package()
                .records
                .iter()
                .find_map(|record| match record {
                    DomainPackageRecord::Population(population)
                        if type_identity_segment(&population.key.package, &population.key.node)
                            == Some(form.population.name.as_str()) =>
                    {
                        Some(population.key.clone())
                    }
                    _ => None,
                });
        let Some(population) = population else {
            errors.push(unresolved(&form.population));
            continue;
        };
        let Ok(maximum) = form.maximum.name.parse::<u64>() else {
            errors.push(AssemblyError {
                cause: AssemblyCause::IllFormedBounds(TypeFormFault::Malformed),
                span: form.maximum.span,
            });
            continue;
        };
        named
            .entry((alias, population.clone()))
            .or_default()
            .push(form.label.span);
        let bound_model = (
            alias.to_owned(),
            model.view.domain_package().model_selection.identity.clone(),
        );
        bounds.entry(bound_model).or_default().insert(
            population.clone(),
            AuthoredBound {
                maximum,
                label: form.label.name.clone(),
                population,
            },
        );
    }
    for ((alias, population), spans) in named {
        if spans.len() > 1 {
            let name = type_identity_segment(&population.package, &population.node).map_or_else(
                || population.node.clone(),
                |segment| super::source_model::qualified(alias, segment),
            );
            ambiguous.push((name, spans));
        }
    }
    for (name, mut spans) in ambiguous {
        spans.sort_by_key(|span| span.start);
        for span in &spans {
            errors.push(AssemblyError {
                cause: AssemblyCause::AmbiguousPopulationBound {
                    name: name.clone(),
                    spans: spans.clone(),
                },
                span: *span,
            });
        }
    }
    if errors.is_empty() {
        Ok(bounds)
    } else {
        Err(errors)
    }
}

/// `models` with each one's authored population bounds (FR-380).
fn apply_population_bounds(
    models: Vec<AdmittedModel>,
    mut bounds: PopulationBounds,
) -> Vec<AdmittedModel> {
    models
        .into_iter()
        .map(|model| {
            match model.alias().and_then(|alias| {
                bounds.remove(&(alias.to_owned(), model.selection().identity.clone()))
            }) {
                Some(held) => model.with_population_bounds(held),
                None => model,
            }
        })
        .collect()
}

/// FR-103, FR-302: the `DeclarationKey` of the operation `name` that the
/// object type `declaring` of the `model` declaration `alias` declares, read
/// from that model's effective view. `None` when the alias, the type or the
/// operation is not in it: a broken invariant of the assembler's own
/// resolution, never a property of the source.
fn operation_key_of(
    models: &[SelectedModel],
    alias: &str,
    declaring: EffectiveId,
    name: &str,
) -> Option<DeclarationKey> {
    let model = models.iter().find(|model| {
        model.alias == alias
            && model
                .view
                .type_identities()
                .values()
                .any(|identity| identity == &declaring)
    })?;
    let owner = model
        .view
        .type_identities()
        .iter()
        .find_map(|(key, identity)| (*identity == declaring).then_some(key))?;
    model
        .view
        .domain_package()
        .records
        .iter()
        .find_map(|record| match record {
            DomainPackageRecord::OperationMember(operation)
                if &operation.owner == owner
                    && member_identity_name(&operation.owner.node, &operation.key.node)
                        == Some(name) =>
            {
                Some(operation.key.clone())
            }
            _ => None,
        })
}

/// FR-104 "Resolution", FR-302: each `operation-body`'s `using` alias
/// resolved to one of the unit's profile selections, and its target
/// `M::T::op` resolved through the selected model's effective view to the
/// declaring operation's `DeclarationKey`, exactly as a `pre` or `post`
/// clause's operation is. An unresolved name refuses at the target. Exactly
/// one body resolves to each key: a second refuses as
/// [`AssemblyCause::DuplicateOperationBody`], naming every body declaration
/// that resolved to the key.
#[implements("FR-096-AC-1", "FR-302-AC-7")]
fn operation_bodies(
    forms: Vec<OperationBodyForm>,
    form_sources: &[Option<RawSourceRef>],
    resolve: &Resolve<'_>,
    predicates: &BTreeSet<&str>,
) -> Result<
    (
        Vec<OperationBodyDeclaration>,
        BTreeMap<DeclarationKey, RawSourceRef>,
    ),
    AssemblyRefusal,
> {
    let Resolve {
        profiles,
        spellings,
        types,
        operations,
        selected,
        exact,
        ..
    } = *resolve;
    let selects_model = model_gate::selects_model(profiles);
    let mut errors = Vec::new();
    let mut bodies = Vec::with_capacity(forms.len());
    let mut body_sources = BTreeMap::new();
    for (form_index, form) in forms.into_iter().enumerate() {
        let original_source = form_sources.get(form_index).and_then(Option::as_ref);
        let error = |cause, span| AssemblyError { cause, span };
        let selection = profiles
            .iter()
            .find(|profile| profile.selection.alias == form.profile.alias)
            .cloned();
        match &selection {
            None => errors.push(error(
                AssemblyCause::UndeclaredAlias {
                    alias: form.profile.alias.clone(),
                },
                form.profile.span,
            )),
            // FR-110 "Layer selection".
            Some(selection) => {
                if let Some(layer) = HeaderLayer::from_identity(&selection.selection.identity) {
                    errors.extend(
                        LayerAdmission::new(layer, predicates, selects_model).operation_body(&form),
                    );
                }
            }
        }
        let (alias, object, member) = match form.target.as_slice() {
            [model, object, member] => (model.name.as_str(), object, member),
            [object, member] => (super::source_model::ALIAS, object, member),
            _ => {
                // The grammar admits any qualified name; only
                // `model-alias::Type::operation` and `Type::operation` name
                // an operation.
                let name = form
                    .target
                    .iter()
                    .map(|segment| segment.name.as_str())
                    .collect::<Vec<_>>()
                    .join("::");
                errors.push(error(
                    AssemblyCause::UnresolvedTypeName { name },
                    form.target_span,
                ));
                continue;
            }
        };
        let context_name = super::source_model::qualified(alias, &object.name);
        let Some(context) = spellings.object_type(original_source, &context_name) else {
            errors.push(error(
                AssemblyCause::UnresolvedTypeName { name: context_name },
                form.target_span,
            ));
            continue;
        };
        let (declaring, declaration) = match operations
            .resolve(
                types,
                context.clone(),
                &member.name,
                exact.bounds(),
                exact.storage(),
            )
            .map_err(|stop| stopped(member.span, stop))?
        {
            OperationLookup::Declared {
                declaring,
                operation,
            } => (
                declaring,
                declaration_copy::operation(operation, exact.bounds(), exact.storage())
                    .map_err(|stop| stopped(member.span, stop))?,
            ),
            OperationLookup::Missing => {
                errors.push(error(
                    AssemblyCause::UnresolvedOperation {
                        context: context_name,
                        operation: member.name.clone(),
                    },
                    member.span,
                ));
                continue;
            }
            OperationLookup::Ambiguous(_) => {
                errors.push(error(
                    AssemblyCause::AmbiguousOperation {
                        context: context_name,
                        operation: member.name.clone(),
                    },
                    member.span,
                ));
                continue;
            }
        };
        let Some(key) = operation_key_of(selected, alias, declaring.clone(), declaration.name())
        else {
            errors.push(error(
                AssemblyCause::ModelType {
                    alias: alias.to_owned(),
                    node: member.name.clone(),
                },
                member.span,
            ));
            continue;
        };
        let Some(selection) = selection else {
            continue;
        };
        if let Some(source) = original_source {
            body_sources.insert(key.clone(), source.clone());
        }
        bodies.push(OperationBodyDeclaration {
            key,
            model: alias.to_owned(),
            label: form.label,
            selection,
            context,
            operation: construct::clause_operation(declaring, declaration),
            parameters: form.parameters,
            body: form.body,
            spans: form.spans,
        });
    }
    let mut by_key: BTreeMap<&DeclarationKey, Vec<Span>> = BTreeMap::new();
    for body in &bodies {
        by_key.entry(&body.key).or_default().push(body.label.span);
    }
    for (key, spans) in by_key {
        if let [_, second, ..] = spans.as_slice() {
            errors.push(AssemblyError {
                cause: AssemblyCause::DuplicateOperationBody {
                    operation: key.clone(),
                    bodies: spans.clone(),
                },
                span: *second,
            });
        }
    }
    if errors.is_empty() {
        Ok((bodies, body_sources))
    } else {
        refuse(errors)
    }
}

/// FR-114 "Behavior": each protocol's `attempt`s' operations, resolved
/// exactly as [`state_clauses`] resolves a `pre`/`post` clause's operation
/// (`types.operation`) and its frame population (`population_of`). The
/// `contracts` list is checked later, at S3 (`check::protocol_clause`),
/// against the unit's own checked state clauses -- unlike a state clause's
/// own operation, which the assembler alone resolves, an attempt's
/// `contracts` entries name *other declarations of the same unit* (FR-114
/// "Behavior"'s `missing_declaration`/`wrong_snapshot` refusals), so
/// checking them here would fail the whole package at E3 over one
/// protocol's own defect rather than refusing that protocol alone at S3,
/// the same way FR-113's own anchor and binder refusals do.
fn protocol_attempts(
    protocols: &[fsl_forms::ProtocolDeclarationForm],
    source_owners: &BTreeMap<String, RawSourceRef>,
    spellings: &ModelSpellings,
    types: &TypeEnvironment,
    operations: &OperationTable,
    models: &[AdmittedModel],
    exact: Exact<'_>,
) -> Result<Vec<Vec<AttemptDeclaration>>, AssemblyRefusal> {
    let mut errors = Vec::new();
    let mut resolved = Vec::with_capacity(protocols.len());
    for protocol in protocols {
        let mut attempts = Vec::with_capacity(protocol.attempts.len());
        for attempt in &protocol.attempts {
            let error = |cause, span| AssemblyError { cause, span };
            let context = spellings.object_type(
                source_owners.get(&protocol.name.name),
                &attempt.context.name,
            );
            let Some(context) = context else {
                errors.push(error(
                    AssemblyCause::UnresolvedTypeName {
                        name: attempt.context.name.clone(),
                    },
                    attempt.context.span,
                ));
                continue;
            };
            let operation = match operations
                .resolve(
                    types,
                    context.clone(),
                    &attempt.operation.name,
                    exact.bounds(),
                    exact.storage(),
                )
                .map_err(|stop| stopped(attempt.operation.span, stop))?
            {
                OperationLookup::Declared {
                    declaring,
                    operation,
                } => construct::clause_operation(
                    declaring,
                    declaration_copy::operation(operation, exact.bounds(), exact.storage())
                        .map_err(|stop| stopped(attempt.operation.span, stop))?,
                ),
                OperationLookup::Missing => {
                    errors.push(error(
                        AssemblyCause::UnresolvedOperation {
                            context: attempt.context.name.clone(),
                            operation: attempt.operation.name.clone(),
                        },
                        attempt.operation.span,
                    ));
                    continue;
                }
                OperationLookup::Ambiguous(_) => {
                    errors.push(error(
                        AssemblyCause::AmbiguousOperation {
                            context: attempt.context.name.clone(),
                            operation: attempt.operation.name.clone(),
                        },
                        attempt.operation.span,
                    ));
                    continue;
                }
            };
            let frame_population =
                match population_of(models, operation.declaring().clone(), types, exact)
                    .map_err(|stop| stopped(attempt.context.span, stop))?
                {
                    Ok(domain) => domain,
                    Err(populations) => {
                        errors.push(error(
                            AssemblyCause::AmbiguousPopulation {
                                context: attempt.context.name.clone(),
                                populations,
                            },
                            attempt.context.span,
                        ));
                        continue;
                    }
                };
            attempts.push(AttemptDeclaration {
                declaration: attempt.declaration,
                operation,
                receiver: context,
                frame_population,
            });
        }
        resolved.push(attempts);
    }
    if errors.is_empty() {
        Ok(resolved)
    } else {
        refuse(errors)
    }
}

/// Each written expression of the window aggregate `atom` with its part:
/// the value, the filter, the `fraction` predicate and the threshold.
fn aggregate_parts(
    atom: &fsl_forms::AggregateAtomForm,
) -> impl Iterator<Item = (super::lowering::AggregatePart, &fsl_forms::ExpressionForm)> {
    use super::lowering::AggregatePart;
    let predicate = match &atom.term.kind {
        fsl_forms::AggregateKindForm::Fraction(predicate) => Some(predicate),
        fsl_forms::AggregateKindForm::Count
        | fsl_forms::AggregateKindForm::Sum
        | fsl_forms::AggregateKindForm::Min
        | fsl_forms::AggregateKindForm::Max
        | fsl_forms::AggregateKindForm::Quantile(_) => None,
    };
    atom.term
        .value
        .iter()
        .map(|value| (AggregatePart::Value, value))
        .chain(
            atom.term
                .filter
                .iter()
                .map(|filter| (AggregatePart::Filter, filter)),
        )
        .chain(predicate.map(|predicate| (AggregatePart::Predicate, predicate)))
        .chain(std::iter::once((AggregatePart::Threshold, &atom.threshold)))
}

#[cfg(test)]
mod refusal_tests;
#[cfg(all(test, not(feature = "test-heavy")))]
mod tests;

#[cfg(all(test, not(feature = "test-heavy")))]
mod dimensionless_tests;

#[cfg(test)]
mod stack_safe_tests;
