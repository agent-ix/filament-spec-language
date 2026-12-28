// SPDX-License-Identifier: AGPL-3.0-or-later
//! Name resolution and typing of Complete-V1 value expressions and function
//! declarations into the typed tree, before any definedness or termination
//! judgment.
//!
//! Every refusal here is made before any charge. Typing is bounded by the
//! declared [`CheckingLimits`] node ceiling, not by nesting depth (ADR-030
//! D-1); reaching a declared limit is `stage_limit_exceeded`, never an
//! admission verdict. The typer itself (`typing`) walks an expression over
//! an explicit heap stack whose frames the node ceiling charges, so its host
//! stack use does not grow with nesting.
//!
//! FR-065 (owner ruling, carried from the QSL-25 spec review): this module
//! retains `infer_form`'s dispatch over [`Expression`] for every `Value`
//! form. **Function-application checking is moved out of this module.**
//! `Self::call` -- the method `infer_form`'s `Expression::Call` arm used to
//! dispatch to, doing the real name resolution, arity check and
//! per-argument typing -- is deleted; its logic now lives in
//! [`super::family::Application`], reached through this module's own
//! `Typer::scope`/`Typer::signatures`/`Typer::type_named`/`Typer::check_as`
//! accessors (widened from private to `pub(crate)` for exactly this one
//! caller). `infer_form`'s `Expression::Call` arm makes one call into that
//! function and holds no semantic logic of its own (FR-065-CON-3). This
//! module still owns function-declaration *typing*'s underlying engine
//! (`bind_parameters`, `check_declared_type`, `check_as`), because a
//! function body is an arbitrary `Expression` and checking one still needs
//! the same general typer every other `Value` form uses --
//! FR-065-CON-1 forbids reimplementing that engine a second time inside the
//! family module, not calling into this module's existing one. What moved
//! is the *entry point*: `check::family::check_declaration_body` (not this
//! module's own `PackageDeclarations::check`) now constructs the `Typer`
//! and drives it for a function declaration's body and measure, so this
//! module's `check.rs` no longer independently decides whether a
//! declaration or a call is admitted. See `check::family`'s own doc for the
//! full account, and for why termination checking (a whole-package call-graph
//! analysis, not a per-declaration one) cannot move the same way.
//! `infer_form` itself carries `#[deny(clippy::wildcard_enum_match_arm)]`
//! (see its own doc) rather than this whole module: the module also holds
//! several pre-existing, unrelated wildcard arms over *other* enums
//! (`ValueType`, `BinaryOperator`) in small type-eligibility helpers that
//! predate this migration and are outside FR-065-CON-1's scope ("no
//! internal representation of any family other than `Value`'s
//! function-declaration and function-application forms") to rework under
//! this ticket. The denial is pointed at the one seam the review actually
//! flagged.

use filament_checked::model::timed::ClockPlaceStep;
use filament_checked::node::{
    Arithmetic, CheckedLiteral, Connective, ConnectiveOrigin, NodeKind, OrderedKind, RecordField,
    RecordSlot, Visit,
};
use filament_semantic_value::node_table::{
    standalone, DebugTable, DebugWith, NodeKeyDebug, NodeList,
};
use fsl_foundation::Span;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::ControlFlow;
use std::sync::Arc;

mod authoring;
#[cfg(all(test, not(feature = "test-heavy")))]
mod declared_type_tests;
mod identity_read;
mod integer_division_range;
mod modulo_interval;
mod native_literal;
mod typing;
use typing::{is_option_some_constructor, OperandRole, TypedOperand};

use super::ir::EqualityProducerData;
use super::lowering::AdmittedModel;
use super::model_spelling::{ModelSpellings, Spelled};
use super::navigation::Relationships;
use super::refusal::{
    CheckCause, CheckingLimitKind, CheckingStage, IdentityForm, IdentityNode, IdentityObserving,
    KeyFault, Obligation, ReservedSlotName, SemanticCheckRefusal, SlotTag, StageLimitCause,
};
use super::source_facts::{BodyBuilder, NodeDraft};
use crate::model::state::{CompositeBounds, MemberBound};
pub use crate::model::variant_declaration::{VariantCaseDeclaration, VariantTypeDeclaration};
use crate::value::definition::{admit_ieee_profile, AdmittedIeeeProfile, DefinitionRole};
use crate::value::enumeration::{mint_variant_id, AdmittedEnumDeclaration};
use filament_checked::key::DeclarationKey;
use filament_checked::model::dispatch::DispatchOperation;
use filament_checked::model::dispatch::DispatchTable;
use filament_checked::model::operation::OperationTable;
use filament_checked::node::NodeId;
use filament_checked::node::Slot;
use filament_exact::Cancel;
use filament_exact::EffectiveId;
use filament_exact::EnumMember;
use filament_exact::EnumShape;
use filament_exact::IllTypedCause;
use filament_exact::MapType;
use filament_exact::NodeKey;
use filament_exact::Presence;
use filament_exact::Rational;
use filament_exact::StorageBox;
use filament_exact::{ArithmeticOperator, OrderingOperator};
use filament_exact::{CardinalityBound, CollectionKind, CollectionType, Integer};
use filament_exact::{Decimal, DecimalType};
use filament_exact::{Value, ValueType};
use filament_semantic_value::absence::AbsenceMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::declaration::{
    admits_equality_conversion, CompositeShape, EqualityOperand, EqualityOperator,
    FieldDeclaration, TypeEnvironment,
};
use filament_semantic_value::enumeration::{EnumMemberIndex, EnumValue};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::quantity::UnitTable;
use filament_semantic_value::quantity::{
    check_comparable, evaluate_quantity_unit, result_unit, IdentifiedUnit, QuantityOperation,
    QuantityRefusal, QuantityUnit, UnitOperation, UnitScope,
};
use fsl_forms::{
    Accumulation, BinaryOperator, BinderQuery, ClauseKind, ExprId, ExprNode, ExprRef,
    FieldInitializer, FunctionDeclaration,
};
use fsl_foundation::source::provenance::RawSourceRef;

/// An enum declaration bound to its source name, with its admitted members.
/// A member `m` is named `name::m`.
#[derive(Clone, Debug)]
pub struct EnumBinding {
    /// The declared source name.
    pub name: String,
    /// The admitted declaration.
    pub declaration: AdmittedEnumDeclaration,
    /// Its admitted members, in FR-141 canonical order (declaration order
    /// for an ordered enum, case-identifier byte order otherwise --
    /// `AdmittedEnumDeclaration::admit` already refuses any other order).
    pub members: Vec<EnumValue>,
    /// The kernel shape of `members`, admitted once when the binding is made.
    shape: EnumShape,
}

impl EnumBinding {
    /// Bind `declaration` to `name` with its admitted `members`, admitting
    /// its kernel shape under `bounds` and `storage`.
    ///
    /// # Errors
    /// The kernel's stop when the shape cannot be admitted.
    pub fn new(
        name: String,
        declaration: AdmittedEnumDeclaration,
        members: Vec<EnumValue>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let shape = EnumShape::construct(
            declaration.declaration().is_ordered(),
            members.iter().map(EnumValue::variant).collect(),
            bounds,
            storage,
        )?;
        Ok(Self {
            name,
            declaration,
            members,
            shape,
        })
    }

    /// This binding's kernel `ValueType::Enum` shape (ADR-013 O-14): the
    /// FR-141 canonical, ranked member list. `self.members` is already in
    /// that order, so each member's rank is exactly its index here. The
    /// returned shape shares the binding's admitted storage.
    pub fn shape(&self) -> EnumShape {
        self.shape.clone()
    }
}

/// A function's resolved signature: its parameters' names paired with each
/// one's resolved `ValueType`, and the resolved result type.
pub(crate) type ResolvedSignature = (Vec<(String, ValueType)>, ValueType);

/// Resolved signatures that stand in for resolving some `functions`
/// entries' own `TypeForm`s, keyed by index into
/// [`PackageDeclarations::functions`]. Only `check` can populate it:
/// `check::checked_dispatch`'s FR-151 synthesized clauses come from an
/// already-resolved model signature, and the FR-091 assembler records the
/// check-owned signature it resolved from each source function's type
/// forms. Every other caller holds the empty default.
#[derive(Debug, Default)]
pub struct ResolvedSignatures(std::collections::BTreeMap<usize, ResolvedSignature>);

impl ResolvedSignatures {
    pub(crate) fn insert(&mut self, index: usize, signature: ResolvedSignature) {
        self.0.insert(index, signature);
    }

    pub(crate) fn get(&self, index: usize) -> Option<&ResolvedSignature> {
        self.0.get(&index)
    }

    /// Take the signature recorded at `index`, if any.
    pub(crate) fn remove(&mut self, index: usize) -> Option<ResolvedSignature> {
        self.0.remove(&index)
    }

    /// The first index at or past `function_count`, if any: an entry naming
    /// no function.
    pub(crate) fn first_out_of_range(&self, function_count: usize) -> Option<usize> {
        self.0
            .range(function_count..)
            .next()
            .map(|(index, _)| *index)
    }
}

/// The declarations of the staged model type admission, held until the
/// check stage stages them under its own bounds and storage.
pub struct StagedTypes {
    composites: Vec<filament_semantic_value::declaration::CompositeDeclaration>,
    objects: Vec<filament_semantic_value::declaration::ObjectTypeDeclaration>,
    limits: filament_semantic_value::declaration::TypeEnvironmentLimits,
}

impl StagedTypes {
    pub(crate) fn new(
        composites: Vec<filament_semantic_value::declaration::CompositeDeclaration>,
        objects: Vec<filament_semantic_value::declaration::ObjectTypeDeclaration>,
        limits: filament_semantic_value::declaration::TypeEnvironmentLimits,
    ) -> Self {
        Self {
            composites,
            objects,
            limits,
        }
    }

    /// Begin the model admission under `bounds` and `storage`. The pending
    /// admission keeps both until the conformance stage completes it.
    pub(crate) fn stage<'a>(
        self,
        bounds: &'a filament_exact::Bounds,
        storage: &'a filament_exact::StorageBudget,
    ) -> filament_semantic_value::declaration::Admission<
        filament_semantic_value::declaration::PendingTypeEnvironment<'a>,
    > {
        TypeEnvironment::stage_model(self.composites, self.objects, self.limits, bounds, storage)
    }
}

/// Read access to a pending model admission whose bounds and storage
/// lifetime the reader does not name.
pub(crate) trait StagedReads {
    /// Run `read` over the pending admission.
    fn read(
        &self,
        read: &mut dyn FnMut(&mut filament_semantic_value::declaration::PendingTypeEnvironment<'_>),
    );
}

impl StagedReads
    for std::cell::RefCell<filament_semantic_value::declaration::PendingTypeEnvironment<'_>>
{
    fn read(
        &self,
        read: &mut dyn FnMut(&mut filament_semantic_value::declaration::PendingTypeEnvironment<'_>),
    ) {
        read(&mut self.borrow_mut());
    }
}

impl std::fmt::Debug for StagedTypes {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("StagedTypes")
    }
}

/// The closed declarations of one package that expressions resolve against.
#[derive(Debug)]
pub struct PackageDeclarations {
    pub(crate) authoring: Option<super::AuthoringObservation>,
    /// The staged model admission, completed once the conformance stage has
    /// judged every model redefinition.
    pub staged_types: Option<StagedTypes>,
    /// The models and the meter their admission counted on, which the
    /// conformance stage continues.
    pub model_inputs: Option<(
        Vec<crate::model::intake::SelectedModel>,
        std::collections::BTreeMap<String, String>,
        crate::model::accounting::NormalizationSteps,
    )>,
    /// Exact identity rows minted by model intake, kept alongside this
    /// package's checked declarations for IR projection after admission.
    pub selected_rows: crate::model::intake::SelectedExactRows,
    /// The declaring source unit's `RawSourceRef` (FR-001), the reference
    /// its caller named and S0 minted. Its authority and identity are the
    /// unit's owner (ADR-013 O-04, FR-091), carried by every declared
    /// record, tuple and function node key (FR-092). The checked graph carries it on for the lock's
    /// `sources` entry. `check` holds no constant owner.
    pub source: fsl_foundation::source::provenance::RawSourceRef,
    /// All admitted source references in canonical owner order.
    pub(crate) sources: Vec<fsl_foundation::source::provenance::RawSourceRef>,
    /// Source owner for each top-level declaration admitted from the
    /// aggregate unit list. A missing entry means the single-source legacy
    /// assembly path, whose owner is `source`.
    pub(crate) source_owners: BTreeMap<String, fsl_foundation::source::provenance::RawSourceRef>,
    /// Source reference for each ordinary function form, by declaration
    /// index, retained for owner-aware occurrence regions.
    pub(crate) function_sources:
        BTreeMap<usize, Option<fsl_foundation::source::provenance::RawSourceRef>>,
    /// The package's name: the package manifest's top-level `name`, required
    /// on every compile or check request (FR-091-OQ-3). It is the `package`
    /// of every source-owned declared or derived node key. A unit label
    /// (`SourceOwner::identity`) is never a package, and nothing here
    /// defaults, falls back or derives it from source text.
    pub package_name: String,
    /// The `protocol_profile` the unit's header selected (FR-110), the law
    /// `DefinitionRef` a protocol node names (FR-093). The assembler sets it
    /// from the header's catalog resolution.
    pub protocol_profile: Option<crate::value::definition::DefinitionReference>,
    /// FR-110: the header-selectable layers the unit's header profiles
    /// resolve to, ascending; the lock's `definition_selections` hold their
    /// `requires` closure.
    pub header_layers: Vec<crate::value::layer::HeaderLayer>,
    /// Authored identity-field names for each checked source object type,
    /// keyed by the source model's declaration key.
    pub(crate) source_object_identity_fields:
        BTreeMap<filament_checked::key::DeclarationKey, Vec<String>>,
    /// Record, tuple and model object-type declarations.
    pub types: TypeEnvironment,
    /// Where each record keeps the fields its ancestors name (FR-359).
    pub model_records: ModelRecords,
    /// The relationships between the admitted models' object types, which
    /// `r.name` navigates (FR-363).
    pub relationships: Relationships,
    /// The model object types' own declared operations (FR-103), resolved
    /// through [`Self::types`]' effective view.
    pub operations: OperationTable,
    /// Enum declarations.
    pub enums: Vec<EnumBinding>,
    /// The admitted models' variant types, ascending by effective identity.
    pub variant_types: Vec<VariantTypeDeclaration>,
    /// The members the models declare with no checked type (FR-056-AC-43).
    pub untyped_members: Vec<UntypedMember>,
    /// `type Name = T;` aliases, which create no declaration identity.
    pub aliases: Vec<(String, ValueType)>,
    /// The names of the unit's own `type Name = T;` aliases.
    pub unit_alias_names: std::collections::BTreeSet<String>,
    /// Each model alias type by its `alias::T` name, with its declaration.
    pub model_type_aliases: BTreeMap<String, crate::value::member::TypeArgumentAlias>,
    /// Each package-owned type name's spelling under a further `model`
    /// alias of the same package (FR-480 "Selections and imports").
    pub(crate) model_spellings: super::model_spelling::ModelSpellings,
    /// The unit's own `profile p = ...;` and `model M = ...;` selection
    /// aliases (FR-091), each with which kind it is, independent of
    /// whether the model's domain package admitted (FR-113 "Refusals"
    /// binder no-shadowing rule reads this: a binder naming one of these
    /// refuses regardless of what its `model` declaration eventually
    /// resolves to).
    pub alias_names: std::collections::BTreeMap<String, super::refusal::AliasKind>,
    /// The unit's own `dimension` and `unit` declaration names (FR-091
    /// "Dimension form"/"Unit form"), independent of `Scope::named_types`
    /// (composites, enums, object types and aliases only) and
    /// `Signatures::declares` (functions and predicates): FR-113 "Refusals"
    /// binder no-shadowing rule reads this too, so a binder naming a
    /// declared dimension or unit refuses the same way as one naming any
    /// other native declaration (FSpec `shared-grammar.md`: "Native
    /// declaration names are unique within the linked package").
    pub native_names: std::collections::BTreeSet<String>,
    /// Qualified names of imported model operations, predicates and clauses.
    pub model_operations: Vec<String>,
    /// Function declarations in declaration order.
    pub functions: Vec<FunctionDeclaration>,
    /// The admitted FR-148 IEEE profile, if the package selects one.
    pub ieee_profile: Option<AdmittedIeeeProfile>,
    /// The S3 limits on the written scale of `decimal(c, s)` literals
    /// (`s3.decimal_literal_scale`, `s3.decimal_literal_scale_total`).
    pub decimal_literal_limits: DecimalLiteralLimits,
    /// The package's admitted `div`/`rem` law, when one was selected.
    pub integer_division: Option<filament_checked::integer_division::AdmittedIntegerDivision>,
    /// FR-151 dispatch-eligible operations a `receiver.member(args)` call may
    /// resolve to, keyed by the receiver's static type and the member name.
    /// Built by the caller (the `crate::model` bridge); the checker only
    /// resolves against it.
    pub dispatch_operations: Vec<DispatchOperation>,
    /// The checked dispatch tables `dispatch_operations` indexes into, ready
    /// for the evaluator. Built by the same caller, with function indices
    /// already resolved against `functions`.
    pub dispatch_tables: Vec<DispatchTable>,
    /// FR-094: every admitted domain package whose declarations a
    /// `Reference<T>`, a model row's member or a clause function names.
    /// `check` keys each such declaration's model node and records it in the
    /// model correspondence, whose only writer it is.
    pub models: Vec<super::lowering::AdmittedModel>,
    /// FR-094: the owner and clause kind of each clause function, keyed by
    /// index into [`Self::functions`]. A function with an entry is keyed
    /// with its declaration's `ModelOwner`; every other function is a
    /// source declaration. `check::checked_dispatch` fills it for the
    /// clause functions it synthesizes.
    pub model_clauses: std::collections::BTreeMap<usize, super::lowering::ModelClause>,
    /// FR-098-AC-34: the mode a replay recompile checks a named function body
    /// under, by function name, overriding the requested mode. A declared
    /// clause function is checked `Linked` whatever this holds.
    pub function_modes:
        std::collections::BTreeMap<String, filament_semantic_value::checking::CheckMode>,
    /// Resolved signatures standing in for some `functions` entries' own
    /// type forms; see [`ResolvedSignatures`].
    pub resolved_signatures: ResolvedSignatures,
    /// FR-096: the span of each declared record, tuple, enum, or selected
    /// model alias, by its declared name, for declarations read from the
    /// unit (the FR-091 assembler fills it). A declaration built by hand has
    /// none, and its `declaration` occurrence then names no region.
    pub declared_type_spans: BTreeMap<String, fsl_foundation::Span>,
    /// FR-096, FR-337: the expression spans of each declaration site that
    /// has an expression tree of its own and is located by an
    /// `Origin::TypeDeclaration` site name (a temporal clause's `holds`
    /// condition), by that name. The FR-091 assembler fills it.
    pub declared_site_spans: BTreeMap<String, fsl_forms::ExpressionSpans>,
    /// FR-096, FR-302: the span of the unit declaration each function
    /// synthesized for dispatch without form spans of its own was derived
    /// from, by index into [`Self::functions`]: every occurrence in such a
    /// function resolves to that span. `link_dispatch` fills it for the
    /// precondition functions it synthesizes from the unit's `pre` clauses.
    pub synthesized_spans: BTreeMap<usize, fsl_foundation::Span>,
    /// FR-569: the span of each source-declared `operation` member, by the
    /// operation's key. The FR-091 assembler fills it.
    pub(super) source_operation_spans: BTreeMap<
        filament_checked::key::DeclarationKey,
        (fsl_foundation::Span, Option<RawSourceRef>),
    >,
    /// FR-569: the span of the declaration of each source operation's body and
    /// effective-precondition function, by index into [`Self::functions`]. It
    /// places the function's `declaration` occurrence only; positions inside
    /// the function resolve as FR-096 states.
    /// `link_dispatch` fills it.
    pub(super) clause_declaration_spans:
        BTreeMap<usize, (fsl_foundation::Span, Option<RawSourceRef>)>,
    /// FR-096-AC-1, ADR-013 C-21: the map of a body embedded in a document.
    /// The spans above are body offsets; with a map, each region resolves
    /// under the document's `RawSourceRef`, shifted by the body's offset in
    /// the document. `None` for a unit that is its own document. `Arc`
    /// so `regions()` shares one map rather than cloning the document and
    /// body text on every call.
    pub embedding: Option<Arc<fsl_foundation::source_map::SourceMap>>,
    /// The `UnitGraph` the assembler admitted over the unit's dimension and
    /// unit declarations (FR-091). Empty when the unit declares none.
    pub units: filament_semantic_value::unit::UnitGraph,
    /// The span of each dimension's and unit's declared name, by its node
    /// key (FR-096).
    pub nominal_spans: BTreeMap<filament_exact::NodeKey, fsl_foundation::Span>,
    /// Each `import ... as a` the S4 source resolution admitted, by its
    /// qualifier `a` (ADR-015 D-1, D-5). An import with no `as` binds no
    /// qualifier (FR-087-AC-13).
    pub imports: BTreeMap<String, super::AdmittedImport>,
    /// FR-091-AC-22: the profile selection each source function's `using`
    /// alias resolved to, by index into [`Self::functions`]. A function
    /// with no `using` alias, or built by hand, has no entry.
    pub function_selections: BTreeMap<usize, fsl_foundation::selection::AuthoredProfileSelection>,
    /// FR-104: the unit's state clauses in declaration order, each header
    /// name resolved by the FR-091 assembler. Clauses and functions share
    /// one selection namespace (FR-109).
    pub state_clauses: Vec<super::state_clause::StateClauseDeclaration>,
    /// Exact keys supplied with the accepted execution-point map. S3 checks
    /// them after the existing shared clause/function ambiguity pass.
    pub execution_point_keys: std::collections::BTreeSet<String>,
    /// FR-112: the unit's protocol declarations in declaration order, each
    /// carrying its own scoped anchors and declaration collection for
    /// FR-113's checker to resolve.
    pub protocols: Vec<fsl_forms::ProtocolDeclarationForm>,
    /// FR-114: each protocol's own `attempt`s, resolved by the FR-091
    /// assembler, index-aligned with [`Self::protocols`]; each
    /// inner list is in the same order as its protocol's own
    /// `ProtocolDeclarationForm::attempts`.
    pub protocol_attempts: Vec<Vec<super::state_clause::AttemptDeclaration>>,
    /// FR-325, FR-326: the unit's `temporal` clauses in declaration order,
    /// each as S2 built it, for the `TemporalTrace` family's `check`.
    pub temporal_clauses: Vec<super::temporal_clause::TemporalDeclaration>,
    /// FR-304: the unit's `abstraction` declarations in declaration order,
    /// each as S2 built it, for `SourceCheckedGraph::abstraction`.
    pub abstractions: Vec<fsl_forms::AbstractionDeclarationForm>,
    /// FSpec FR-490: the unit's `guarantee` declarations in declaration
    /// order, each as S2 built it, for `SourceCheckedGraph::implementation_guarantees`.
    pub guarantees: Vec<fsl_forms::GuaranteeDeclarationForm>,
    /// FR-1064: the unit's `induction` declarations in declaration order,
    /// each as S2 built it, for `SourceCheckedGraph::inductions`.
    pub inductions: Vec<fsl_forms::InductionDeclarationForm>,
    /// FSpec FR-491: the unit's `compose` declarations in declaration order,
    /// each as S2 built it, for `SourceCheckedGraph::compositions`.
    pub compositions: Vec<fsl_forms::CompositionDeclarationForm>,
    /// FR-311, FR-392: the unit's `random`, `reward`, `workload` and
    /// `probabilistic` declarations in declaration order, each as S2 built
    /// it, for the `Probabilistic` family's check (FR-185, FR-186).
    pub probabilistic: Vec<super::ProbabilisticDeclaration>,
    /// FR-165: the unit's state-graph claims in declaration order, each with
    /// its profile and `over` type resolved, for the `StateGraph` family's
    /// `check`.
    pub state_graph_claims: Vec<super::state_graph_claim::StateGraphDeclaration>,
    /// FR-754: each bounded synthesis form in declaration order, resolved
    /// against this package's admitted type environment by `check`.
    pub synthesis_forms: Vec<fsl_forms::SynthesisForm>,
    /// FR-110, FR-326: the unit's header profile selections the
    /// `TemporalTrace` family's catalog holds, in source order. A clause is
    /// checked under the one of them, or refuses when there is none or
    /// several.
    pub temporal_selections: Vec<super::temporal_clause::TemporalSelection>,
    /// The complete timed declaration forms S2 built, in source order for
    /// FR-230's S3 check and located refusals.
    pub timed_forms: Vec<super::assemble::TimedDeclaration>,
    /// FR-230: the unit's clock-reading declarations in source order, which
    /// have no checked node; S3 checks each body and expands each call.
    pub clock_reading: Vec<super::assemble::ClockReadingDeclaration>,
    /// The unit's admitted dimension equivalences (FR-091, FSpec FR-142
    /// "Dimension equivalence"), in source order.
    pub dimension_equivalences: Vec<super::assemble::DimensionEquivalence>,
    /// The `taskset`, `schedulable` and `response` forms S2 built, in source
    /// order, for FSL FR-246's S3 check.
    pub task_set_forms: Vec<super::task_set::TaskSetDeclaration>,
    /// Source forms for verification plans. They remain outside the checked
    /// clause graph and are checked at S3 (FR-753).
    pub verification_plans: Vec<fsl_forms::VerificationPlanForm>,
    /// FR-230, FR-233: the time source of each timed model, which a
    /// `model-time` clause binds (FR-234). The assembler starts this empty;
    /// S3 checks source `time` members into it. A caller that already holds
    /// a model's checked time source may supply it directly.
    pub time_sources: Vec<super::temporal_clause::ModelTimeSource>,
    /// FR-110, FR-186: every header profile selection of the unit, in source
    /// order, for a `probabilistic` claim's `using` alias to resolve against.
    pub profile_selections: Vec<fsl_foundation::selection::AuthoredProfileSelection>,
    /// FR-171, FR-172: the unit's `hyper` clauses and `relation`s in
    /// declaration order, each as S2 built it, for the `TemporalTrace`
    /// family's `check`.
    pub hyper_clauses: Vec<super::hyper_clause::HyperDeclaration>,
    /// FR-103: each domain-package operation `requires`/`ensures` clause the
    /// driver parsed, with its operation resolved, checked beside the state
    /// clauses. Checking yields a refusal or nothing.
    pub operation_clauses: Vec<super::OperationClauseDeclaration>,
    /// FR-366: each type-level `Invariant` clause the driver parsed, with its
    /// owner resolved, checked beside the state clauses. A checked invariant
    /// adds no declaration, claim or requirement record.
    pub type_invariants: Vec<super::TypeInvariantDeclaration>,
    /// FR-124: the unit's `terminal` declarations in declaration order, each
    /// resolved by the FR-091 assembler and checked beside the state clauses.
    pub terminals: Vec<super::TerminalClauseDeclaration>,
    /// Test-only: check a package whose timed model holds clocks, time
    /// invariants or urgency without refusing it as not emitted (FR-230).
    pub emit_unwritten_timed_members: bool,
    /// FR-135 to FR-137: the unit's `refinement` declarations in declaration
    /// order, each resolved by the FR-091 assembler and checked after the
    /// state clauses.
    pub refinements: Vec<super::RefinementDeclaration>,
    /// FR-447: the unit's `hybrid` declarations in declaration order, each
    /// with its `using` alias resolved by the FR-091 assembler.
    pub hybrids: Vec<super::HybridDeclaration>,
    /// FR-354: the unit's declaration forms of selected extensions in source
    /// order, each as S2 built it.
    pub extension_forms: Vec<fsl_forms::ExtensionForm>,
    /// FR-354: the extension definitions the unit selects, held after the
    /// catalog validated them. S3 reads held definitions only.
    pub held_extensions: crate::library::extension::HeldExtensions,
    /// FR-447: the unit's hybrid claims in declaration order, the `temporal`
    /// clauses whose `over` type names one of [`Self::hybrids`], each with its
    /// `using` alias resolved by the FR-091 assembler.
    pub hybrid_claims: Vec<super::HybridClaimDeclaration>,
    /// FR-147: the unit's `refinement_internals` input, supplied beside the
    /// source and unchecked (FSpec FR-375): a JSON array of `{"refinement":
    /// name, "internal": [class, ...]}` objects. `None` is the empty list.
    pub refinement_internals: Option<serde_json::Value>,
    /// FR-337 "Aggregate formula emission": the selected timestamped-event
    /// clock unit of each clause whose clock the caller already knows, so a
    /// `duration` window converts both bounds to it (FSpec FR-370).
    pub clock_units: Vec<super::temporal_clause::ClockUnitSelection>,
    /// FR-135: the refinement features this build has built. A build
    /// capability, not a request parameter; only a test replaces it.
    pub refinement_support: super::RefinementSupport,
    /// Test-only: check a package that holds a `refinement` declaration
    /// without refusing it as not emitted (FR-135).
    pub emit_unwritten_refinements: bool,
    /// Test-only: check a package whose protocol names a construct S4 does
    /// not write yet ([`ProtocolConstruct`](super::ProtocolConstruct))
    /// without refusing it as not emitted, so the S3 facts and the
    /// refinement rules over it stay testable until S4 writes it (FR-383).
    pub emit_unwritten_protocols: bool,
    /// FR-103, FR-302: the unit's `operation-body` declarations in
    /// declaration order, each resolved to its operation's `DeclarationKey`
    /// by the FR-091 assembler. At most one per key.
    pub operation_bodies: Vec<super::OperationBodyDeclaration>,
    /// Original authoring source, retained by resolved body identity, never its local label.
    pub(super) operation_body_sources:
        BTreeMap<filament_checked::key::DeclarationKey, RawSourceRef>,
    /// FR-103, FR-302: the effective view of each selected `model`
    /// declaration, by its alias, with `has_body` set from the unit's
    /// `operation-body` declarations that resolved into it. A model no body
    /// names holds its admitted view, whose `has_body` is false throughout.
    /// Dispatch linking reads a called operation's family from these views.
    pub selected_views: BTreeMap<String, crate::model::normalize::EffectiveView>,
    /// The byte limit every node identity of this package encodes under
    /// (`identity.input_bytes`), carried from the assembly that built it.
    pub identity: filament_semantic_value::identity_limits::IdentityLimits,
}

impl PackageDeclarations {
    /// Observe this package's ordinary check for a single authoring query.
    pub fn with_authoring(mut self, observation: super::AuthoringObservation) -> Self {
        self.authoring = Some(observation);
        self
    }
    /// These declarations, to be checked without refusing a timed model's
    /// clocks, time invariants or urgency as not emitted, so the S3 value
    /// (`SourceCheckedGraph::timed_models`) stays testable until S4 writes it
    /// (FR-230).
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub fn with_unwritten_timed_members(mut self) -> Self {
        self.emit_unwritten_timed_members = true;
        self
    }

    /// These declarations, to be checked without refusing a `refinement`
    /// declaration as not emitted, so the S3 value
    /// (`SourceCheckedGraph::refinements`) stays testable until S4 writes it
    /// (FR-135).
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub fn with_unwritten_refinements(mut self) -> Self {
        self.emit_unwritten_refinements = true;
        self
    }

    /// These declarations, to be checked without refusing a protocol that
    /// names a construct S4 does not write yet as not emitted (FR-383).
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub fn with_unwritten_protocols(mut self) -> Self {
        self.emit_unwritten_protocols = true;
        self
    }

    /// These declarations with the unit's `refinement_internals` input
    /// (FR-147).
    #[must_use]
    pub fn with_refinement_internals(mut self, value: serde_json::Value) -> Self {
        self.refinement_internals = Some(value);
        self
    }

    /// These declarations with the extension definitions the unit selects,
    /// held after validation (FR-354 "Definition validation").
    #[must_use]
    pub fn with_extensions(mut self, held: crate::library::extension::HeldExtensions) -> Self {
        self.held_extensions = held;
        self
    }

    /// These declarations with the selected timestamped-event clock unit of
    /// each clause `units` names (FR-337 "Aggregate formula emission").
    #[must_use]
    pub fn with_clock_units(
        mut self,
        units: Vec<super::temporal_clause::ClockUnitSelection>,
    ) -> Self {
        self.clock_units = units;
        self
    }

    /// These declarations with the clock configuration of each clock role
    /// `clocks` names, keyed by clock name as a request's `clocks` member is
    /// (FR-640): every `temporal` clause that writes that role reads it. An
    /// in-process caller passes the configurations the request path takes, so
    /// a role-clock timed clause has the same binding unit either way (FR-933).
    #[must_use]
    pub fn with_clock_configurations<C>(self, clocks: &BTreeMap<String, C>) -> Self
    where
        for<'a> crate::model::carried::ClockFact: From<&'a C>,
    {
        let units = self
            .temporal_clauses
            .iter()
            .filter_map(|clause| {
                let clock = clocks.get(&clause.form.clock.as_ref()?.text)?;
                Some(super::temporal_clause::ClockUnitSelection {
                    declaration_span: clause.span,
                    clock: clock.into(),
                })
            })
            .collect();
        self.with_clock_units(units)
    }

    /// These declarations, to be checked as a build that has built only
    /// `support` (FR-135).
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub fn with_refinement_support(mut self, support: super::RefinementSupport) -> Self {
        self.refinement_support = support;
        self
    }

    /// Test fixture declarations retaining the genuine admission operation.
    #[cfg(any(test, feature = "test-support"))]
    pub fn fixture_with_selected_models(
        source: fsl_foundation::source::provenance::RawSourceRef,
        package_name: impl Into<String>,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        selected: crate::model::intake::SelectedModels,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let crate::model::intake::SelectedModelsParts {
            entries,
            versions,
            meter,
            rows,
            record_clauses: _,
        } = selected.into_parts();
        let mut declarations = Self::new(source, package_name, identity);
        declarations.models = entries
            .iter()
            .map(|entry| super::AdmittedModel::from_view(&entry.view, bounds, storage))
            .collect::<Result<_, _>>()?;
        declarations.model_inputs = Some((entries, versions, meter));
        declarations.selected_rows = rows;
        Ok(declarations)
    }

    /// A package declared by the source unit `source` names, with no
    /// declaration yet and no protocol profile, whose node identities encode
    /// under `identity`.
    pub fn new(
        source: fsl_foundation::source::provenance::RawSourceRef,
        package_name: impl Into<String>,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Self {
        Self {
            authoring: None,
            model_inputs: None,
            selected_rows: Default::default(),
            staged_types: None,
            source: source.clone(),
            sources: vec![source],
            source_owners: BTreeMap::new(),
            function_sources: BTreeMap::new(),
            package_name: package_name.into(),
            protocol_profile: None,
            header_layers: Vec::new(),
            source_object_identity_fields: BTreeMap::new(),
            types: TypeEnvironment::default(),
            model_records: ModelRecords::default(),
            relationships: Relationships::default(),
            operations: OperationTable::default(),
            enums: Vec::new(),
            variant_types: Vec::new(),
            untyped_members: Vec::new(),
            aliases: Vec::new(),
            unit_alias_names: std::collections::BTreeSet::new(),
            model_type_aliases: BTreeMap::new(),
            model_spellings: super::model_spelling::ModelSpellings::default(),
            alias_names: std::collections::BTreeMap::new(),
            native_names: std::collections::BTreeSet::new(),
            model_operations: Vec::new(),
            functions: Vec::new(),
            ieee_profile: None,
            decimal_literal_limits: DecimalLiteralLimits::default(),
            integer_division: None,
            dispatch_operations: Vec::new(),
            dispatch_tables: Vec::new(),
            models: Vec::new(),
            model_clauses: std::collections::BTreeMap::new(),
            function_modes: std::collections::BTreeMap::new(),
            resolved_signatures: ResolvedSignatures::default(),
            declared_type_spans: BTreeMap::new(),
            declared_site_spans: BTreeMap::new(),
            synthesized_spans: BTreeMap::new(),
            source_operation_spans: BTreeMap::new(),
            clause_declaration_spans: BTreeMap::new(),
            embedding: None,
            units: filament_semantic_value::unit::UnitGraph::default(),
            nominal_spans: BTreeMap::new(),
            imports: BTreeMap::new(),
            function_selections: BTreeMap::new(),
            state_clauses: Vec::new(),
            execution_point_keys: std::collections::BTreeSet::new(),
            protocols: Vec::new(),
            protocol_attempts: Vec::new(),
            temporal_clauses: Vec::new(),
            abstractions: Vec::new(),
            guarantees: Vec::new(),
            inductions: Vec::new(),
            compositions: Vec::new(),
            probabilistic: Vec::new(),
            state_graph_claims: Vec::new(),
            synthesis_forms: Vec::new(),
            temporal_selections: Vec::new(),
            timed_forms: Vec::new(),
            clock_reading: Vec::new(),
            dimension_equivalences: Vec::new(),
            task_set_forms: Vec::new(),
            verification_plans: Vec::new(),
            time_sources: Vec::new(),
            profile_selections: Vec::new(),
            hyper_clauses: Vec::new(),
            operation_clauses: Vec::new(),
            type_invariants: Vec::new(),
            terminals: Vec::new(),
            emit_unwritten_timed_members: false,
            refinements: Vec::new(),
            hybrids: Vec::new(),
            extension_forms: Vec::new(),
            held_extensions: crate::library::extension::HeldExtensions::default(),
            hybrid_claims: Vec::new(),
            refinement_internals: None,
            clock_units: Vec::new(),
            refinement_support: super::RefinementSupport::BUILD,
            emit_unwritten_refinements: false,
            emit_unwritten_protocols: false,
            operation_bodies: Vec::new(),
            operation_body_sources: BTreeMap::new(),
            selected_views: BTreeMap::new(),
            identity,
        }
    }

    /// FR-302: the unit's body for the operation `key`, if one resolved to
    /// it.
    pub fn operation_body(
        &self,
        key: &filament_checked::key::DeclarationKey,
    ) -> Option<&super::OperationBodyDeclaration> {
        self.operation_bodies.iter().find(|body| &body.key == key)
    }

    /// FR-103, FR-302: the unit `pre` and `post` clauses that resolved to
    /// the operation `key`, in declaration order.
    pub fn unit_clauses_for(
        &self,
        key: &filament_checked::key::DeclarationKey,
    ) -> Vec<&super::StateClauseDeclaration> {
        self.state_clauses
            .iter()
            .filter(|clause| clause.operation_key.as_ref() == Some(key))
            .collect()
    }

    /// The unit's owner, `SourceOwner{authority, identity}` taken from its
    /// `RawSourceRef` (FR-001).
    pub fn owner(&self) -> super::node_key::SourceOwner {
        super::node_key::SourceOwner::from(&self.source)
    }
}

/// What the checker knows of a model's record value types and event types
/// beyond their composite declarations (FR-359).
///
/// A checked field read names its field by the record it is typed at and the
/// name there. The value read is a child of that record, whose effective
/// fields are ordered by their own keys, and which may redefine the field
/// under another name (FR-082). This holds, for each record that redefines an
/// ancestor's field under a different name, the name of its own field; a
/// record with no such field keeps every field under its name. It also holds
/// which declarations are event types, which FR-208 gives no equality.
#[derive(Clone, Default, Eq, PartialEq)]
pub struct ModelRecords {
    /// By the value's declaration and the declaration the read is typed at,
    /// then the name there: a read looks a borrowed name up and allocates
    /// nothing, and a package with no redefinition under another name
    /// holds an empty map.
    renamed: BTreeMap<(filament_exact::NodeKey, filament_exact::NodeKey), BTreeMap<String, String>>,
    events: BTreeSet<filament_exact::NodeKey>,
    /// Authored tuple positions mapped to data positions; clocks have no data slot.
    tuple_positions: BTreeMap<filament_exact::NodeKey, Vec<Option<usize>>>,
}

impl DebugWith for ModelRecords {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            renamed,
            events,
            tuple_positions,
        } = self;
        f.debug_struct("ModelRecords")
            .field(
                "renamed",
                &renamed
                    .iter()
                    .map(|(key, value)| {
                        (
                            (NodeKeyDebug(&key.0, table), NodeKeyDebug(&key.1, table)),
                            value,
                        )
                    })
                    .collect::<Vec<_>>(),
            )
            .field("events", &NodeList(events.iter(), table))
            .field(
                "tuple_positions",
                &tuple_positions
                    .iter()
                    .map(|(key, positions)| (NodeKeyDebug(key, table), positions))
                    .collect::<Vec<_>>(),
            )
            .finish()
    }
}

impl std::fmt::Debug for ModelRecords {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl ModelRecords {
    /// Record that the record `value` keeps the field `name` of the record
    /// `read_at` under its own field `own`.
    pub(crate) fn rename(
        &mut self,
        value: filament_exact::NodeKey,
        read_at: filament_exact::NodeKey,
        name: impl Into<String>,
        own: impl Into<String>,
    ) {
        self.renamed
            .entry((value, read_at))
            .or_default()
            .insert(name.into(), own.into());
    }

    /// Record that `declaration` is an event type.
    pub(crate) fn declare_event(&mut self, declaration: filament_exact::NodeKey) {
        self.events.insert(declaration);
    }

    pub(crate) fn declare_tuple_positions(
        &mut self,
        declaration: filament_exact::NodeKey,
        positions: Vec<Option<usize>>,
    ) {
        self.tuple_positions.insert(declaration, positions);
    }

    /// Every entry of `other`.
    pub(crate) fn extend(&mut self, other: ModelRecords) {
        for (key, names) in other.renamed {
            self.renamed.entry(key).or_default().extend(names);
        }
        self.events.extend(other.events);
        self.tuple_positions.extend(other.tuple_positions);
    }

    /// The name under which a value of `declaration` keeps `field`.
    fn own_name<'f>(
        &'f self,
        declaration: filament_exact::NodeKey,
        field: &'f RecordField,
    ) -> &'f str {
        self.renamed
            .get(&(declaration, field.declaration()))
            .and_then(|names| names.get(field.name()))
            .map_or(field.name(), String::as_str)
    }
}

/// The S3 limits on the written scale of `decimal(c, s)` literals (FR-093
/// "Decimal constructors"; FR-255).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DecimalLiteralLimits {
    /// `s3.decimal_literal_scale`: the largest written scale of one literal.
    pub scale: u64,
    /// `s3.decimal_literal_scale_total`: the largest total of the written
    /// scales of the literals of one checked package.
    pub total: u64,
}

impl Default for DecimalLiteralLimits {
    fn default() -> Self {
        Self {
            scale: 65_535,
            total: 1_048_576,
        }
    }
}

/// Everything names resolve against, apart from function bodies.
pub struct Scope {
    pub(crate) authoring: Option<super::AuthoringObservation>,
    /// The limits on decimal literal scale, and the total counted so far.
    decimal_literal_limits: DecimalLiteralLimits,
    decimal_literal_total: fsl_foundation::tally::Tally,
    /// Fixed once built: [`Self::index`] is derived from it.
    types: TypeEnvironment,
    /// Where a record value keeps the fields its ancestors name (FR-359).
    model_records: ModelRecords,
    /// The unit bounds on the slots of the admitted models' records and
    /// tuples (FSpec FR-154 "Unit bounds").
    unit_bounds: CompositeBounds,
    /// The bounds of the model alias each source function parameter and
    /// result is typed by, by function name (FSpec FR-154-AC-31).
    signature_bounds: BTreeMap<String, SignatureBounds>,
    /// The relationship ends a receiver type navigates (FR-363).
    relationships: Relationships,
    /// Fixed once built, like `types`.
    enums: Vec<EnumBinding>,
    /// The admitted models' variant types, as the assembler ordered them.
    /// A source name `M::T` resolves to one through [`Self::index`].
    variant_types: Vec<VariantTypeDeclaration>,
    /// The model object types' own declared operations (FR-103).
    operations: OperationTable,
    pub(crate) ieee_profile: Option<AdmittedIeeeProfile>,
    /// The IEEE package-selection trigger recorded from resolved declarations.
    /// Every body float originates in a declaration: constants and conversion
    /// into floats are unavailable, and model float intake is refused. Any new
    /// source of floats must also extend this trigger before checking its body.
    ieee_operation: bool,
    pub(crate) integer_division:
        Option<filament_checked::integer_division::AdmittedIntegerDivision>,
    pub(crate) complete_value: bool,
    /// The FSL-only node facts of every body this unit publishes (FR-400).
    pub(crate) facts: super::source_facts::SourceFactsCell,
    /// The names of the concrete populations of the unit's models, which
    /// refuse `unsupported_construct`/`expression-form` where no refinement
    /// reads them (FR-139).
    pub(crate) known_populations: Vec<String>,
    /// The object type and path of every clock place of the unit's timed
    /// models, which `ref(p)` names (FR-230 "Clock references").
    clock_places: Vec<(EffectiveId, Vec<ClockPlaceStep>, Option<NodeKey>)>,
    /// The guarded clock places named by presence reads in data clauses.
    clock_presence_places: Vec<super::timed_model::PresencePlace>,
    /// The names of the unit's clock-reading declarations (FR-230): a call
    /// of one that reaches the value checker is outside every place that
    /// admits it.
    clock_reading: BTreeSet<String>,
    /// The names of the history fields the unit's refinements declare
    /// (FR-138). A field of that name is the refinement's own, so a state
    /// clause that reads it refuses `missing-name`.
    pub(crate) history_names: Vec<String>,
    /// Every admitted model currently uses `filament.model.complete/v1`; an
    /// absent model keeps the historical exact-edge typing rule.
    pub(crate) complete_model: bool,
    /// The package-owned type names each unit's model aliases spell (FR-480
    /// "Selections and imports").
    model_spellings: ModelSpellings,
    /// The members the models declare with no checked type (FR-056-AC-43).
    untyped_members: Vec<UntypedMember>,
    /// The source unit of each top-level declaration, by declared name; a
    /// name with no entry is the primary unit's.
    source_owners: BTreeMap<String, RawSourceRef>,
    /// The primary source unit, owner of a declaration with no entry above.
    primary_source: Option<RawSourceRef>,
    /// The names of the unit's own `type Name = T;` aliases.
    own_aliases: BTreeSet<String>,
    /// Each model alias type by its `alias::T` name, with its declaration.
    model_aliases: BTreeMap<String, crate::value::member::TypeArgumentAlias>,
    /// Admitted systems-model ports by their package identity and source
    /// artifact name, with the exact declaration and owning object type
    /// used by a role.
    model_ports: BTreeMap<(String, String), (DeclarationKey, EffectiveId)>,
    pub(crate) dispatch_operations: Vec<DispatchOperation>,
    /// FR-150: each object type a `symmetric` population covers, with that
    /// population's declaration key.
    symmetric_objects: BTreeMap<EffectiveId, DeclarationKey>,
    /// The by-name lookups over the declared types, enums, aliases and
    /// model operations, built once by [`Self::new`]. Aliases and
    /// model operations are only ever looked up by name, so only this index
    /// holds them.
    index: ScopeIndex,
    /// Each admitted import by its qualifier (ADR-015 D-5).
    imports: BTreeMap<String, super::AdmittedImport>,
}

filament_semantic_value::debug_with_struct!(Scope, "Scope" { types: plain, model_records: with, relationships: plain, enums: plain, variant_types: with, operations: plain, ieee_profile: plain, ieee_operation: plain, integer_division: plain, complete_value: plain, known_populations: plain, clock_places: plain, clock_presence_places: plain, clock_reading: plain, history_names: plain, complete_model: plain, dispatch_operations: plain, symmetric_objects: plain, index: plain, imports: values });

/// Drops the chain of imported checked graphs over an explicit stack
/// (ADR-030): each import holds its library's graph, whose scope holds that
/// library's own imports, so a derived drop would recurse once per library
/// of an import chain.
/// A [`Scope`] as one source unit reads its type names: a package-owned
/// type `M::T` resolves through that unit's model alias `M` (FR-480
/// "Selections and imports").
#[derive(Clone, Copy)]
pub(crate) struct SourceScope<'a> {
    pub(crate) scope: &'a Scope,
    pub(crate) source: Option<&'a RawSourceRef>,
    domain_owner: Option<&'a DeclarationKey>,
    /// The bounds and storage the types this unit resolves are built under.
    pub(crate) exact: super::exact_ops::Exact<'a>,
}

impl<'a> SourceScope<'a> {
    pub(crate) fn observe_source_reference_type(
        &self,
        name: &fsl_forms::NameForm,
        object: Option<&EffectiveId>,
    ) {
        if let Some(query) = self.scope.authoring.as_ref() {
            if self.domain_owner.is_none()
                && self.source.or(self.scope.primary_source.as_ref())
                    == Some(query.source().reference())
            {
                query.reference_type(name, object, &self.scope.model_spellings, self.source);
            }
        }
    }

    fn domain_qualifier(&self, name: &str) -> Option<&'a DeclarationKey> {
        self.domain_owner.filter(|_| name.contains("::"))
    }

    fn alias_declaration(&self, name: &str) -> Option<crate::value::member::TypeArgumentAlias> {
        match self.domain_qualifier(name) {
            Some(owner) => self.scope.model_spellings.domain_alias(owner, name),
            None => self.scope.alias_declaration(name),
        }
    }

    fn form_bounds(&self, form: &fsl_forms::TypeForm) -> Vec<MemberBound> {
        self.scope
            .form_bounds_by(form, |name| self.alias_declaration(name))
    }

    /// Every type `name` binds in this unit; see [`Scope::named_types`].
    pub(crate) fn named_types(&self, name: &str) -> &'a [ValueType] {
        match self.domain_qualifier(name) {
            Some(owner) => self
                .scope
                .model_spellings
                .domain_type(owner, name)
                .map_or(&[], |binding| binding.types.as_slice()),
            None => self.scope.named_types(self.source, name),
        }
    }

    /// The unit `name` names in this unit; see [`Scope::unit_named`].
    pub(crate) fn unit_named(&self, name: &str) -> Option<filament_exact::UnitId> {
        match self.domain_qualifier(name) {
            Some(owner) => self.scope.model_spellings.domain_unit(owner, name),
            None => self.scope.unit_named(self.source, name),
        }
    }

    /// The packages declaring the bare unit `name`; see
    /// [`Scope::unit_packages`].
    pub(crate) fn unit_packages(&self, name: &str) -> Vec<String> {
        self.scope.unit_packages(self.source, name)
    }

    /// Whether `name` names an unbounded package Rational in this unit; see
    /// [`ModelSpellings::unbounded_rational`](super::model_spelling::ModelSpellings::unbounded_rational).
    pub(crate) fn unbounded_rational(&self, name: &str) -> bool {
        let spellings = &self.scope.model_spellings;
        match self.domain_qualifier(name) {
            Some(owner) => spellings.domain_unbounded_rational(owner, name),
            None => spellings.unbounded_rational(self.source, name),
        }
    }

    /// The object type `name` names in this unit; see
    /// [`Scope::object_type_named`].
    pub(crate) fn object_type_named(&self, name: &str) -> Option<EffectiveId> {
        match self.domain_qualifier(name) {
            Some(owner) => self
                .scope
                .model_spellings
                .domain_type(owner, name)?
                .object
                .clone(),
            None => self.scope.object_type_named(self.source, name),
        }
    }

    fn variant_type_named(&self, name: &str) -> Option<&'a VariantTypeDeclaration> {
        match self.domain_qualifier(name) {
            Some(owner) => {
                let binding = self.scope.model_spellings.domain_type(owner, name)?;
                self.scope.variant_type(binding.variant.clone()?)
            }
            None => self.scope.variant_type_named(self.source, name),
        }
    }

    fn variant_case_named(&self, name: &str) -> Option<(EnumShape, &'a EnumValue)> {
        let (type_name, case) = name.rsplit_once("::")?;
        let declared = self.variant_type_named(type_name)?;
        let member = declared
            .members()
            .iter()
            .find(|value| value.case() == case)?;
        Some((declared.shape(), member))
    }

    /// The selected package this unit binds its model alias `alias` to, for
    /// a static protocol role that acts on a whole model (FR-480
    /// "Selections and imports").
    pub(crate) fn model_selection(
        &self,
        alias: &str,
    ) -> Option<&'a filament_checked::model::domain_package::DomainPackageRef> {
        self.scope.model_spellings.selection(self.source, alias)
    }

    /// The selected Port declaration `M::artifact` names in this unit, through
    /// the package the unit binds `M` to, and the owning effective object
    /// type that provides its runtime value context.
    pub(crate) fn model_port(&self, name: &str) -> Option<(&'a DeclarationKey, &'a EffectiveId)> {
        let (alias, artifact) = name.split_once("::")?;
        let package = self.model_selection(alias)?;
        self.scope
            .model_ports
            .get(&(package.identity.clone(), artifact.to_owned()))
            .map(|(key, owner)| (key, owner))
    }
}

impl Drop for Scope {
    fn drop(&mut self) {
        let mut pending: Vec<Arc<super::SourceCheckedGraph>> = std::mem::take(&mut self.imports)
            .into_values()
            .map(|import| import.graph)
            .collect();
        while let Some(graph) = pending.pop() {
            if let Ok(mut graph) = Arc::try_unwrap(graph) {
                pending.extend(
                    std::mem::take(&mut graph.scope.imports)
                        .into_values()
                        .map(|import| import.graph),
                );
            }
        }
    }
}

/// `Scope`'s by-name lookups, keyed by the parsed parts of a name,
/// so resolving a name is a map lookup, not a scan of every declaration.
#[derive(Debug, Default)]
struct ScopeIndex {
    /// Every type a declared name binds, in resolution order: aliases,
    /// composites, enums, then object types. More than one is ambiguous.
    types: BTreeMap<String, Vec<ValueType>>,
    /// Enum name, then member case, to each (binding, member) position in
    /// [`Scope::enums`] that declares it. A member `m` of enum `E` is
    /// written `E::m`.
    enum_members: BTreeMap<String, BTreeMap<String, Vec<(usize, usize)>>>,
    /// Every declared model operation name.
    model_operations: BTreeSet<String>,
    /// Each enum shape's first binding position in [`Scope::enums`], and
    /// the member index holding exactly that shape's members.
    enum_shapes: BTreeMap<EnumShape, (usize, EnumMemberIndex)>,
    /// Each object type name's first declaration, in `object_types()`
    /// order.
    object_types: BTreeMap<String, EffectiveId>,
    /// The checked `VariantId -> EnumValue` index over every binding's
    /// members, in binding then member order (ADR-013 T-6).
    enum_member_index: EnumMemberIndex,
    /// Variant type name, then case, to the position of the variant type in
    /// [`Scope::variant_types`] and of the case in its runtime members.
    variant_cases: BTreeMap<String, BTreeMap<String, (usize, usize)>>,
    /// Each variant type's enum shape to the type's position in
    /// [`Scope::variant_types`].
    variant_shapes: BTreeMap<EnumShape, usize>,
    /// Every case name of every variant type, for the bare-case refusal.
    bare_cases: BTreeSet<String>,
    /// Each protocol declaration's name to its index in the unit's
    /// protocols (FR-218: a protocol reference binds a local protocol only).
    protocols: BTreeMap<String, usize>,
    /// Each unit the unit declares, by its declared name (FR-091 "Dimension
    /// and unit declarations": a unit is used by name outside a type form).
    /// A quantity literal names its unit here (FR-185).
    units: BTreeMap<String, filament_exact::UnitId>,
}

/// The units `graph` declares by their declared name, read from `declared`,
/// the table built over the same graph, leaving out the units of a selected
/// package (`packages`), which a bare name reaches only when exactly one
/// package declares it ([`ModelSpellings::declaring_packages`]).
fn unit_ids_by_name(
    graph: &filament_semantic_value::unit::UnitGraph,
    declared: &filament_semantic_value::quantity::UnitTable,
    packages: &[filament_exact::UnitId],
) -> BTreeMap<String, filament_exact::UnitId> {
    graph
        .units()
        .filter(|unit| !packages.contains(&unit.id()))
        .filter_map(|unit| {
            let name = declared
                .nominal_node(&unit.key())
                .map(|node| node.declaration.qualified_declaration.as_slice());
            match name {
                Some([name]) => Some((name.clone(), unit.id())),
                _ => None,
            }
        })
        .collect()
}

/// The units a domain package declares in its own document, by their authored
/// name: the unit table a type of that package resolves its `unit` against
/// (FR-505-AC-7, AC-9), whether or not the compiling unit declares a unit of
/// the same name (the compiling unit's own unit of that name takes the name).
pub(crate) fn model_unit_ids(
    model: &crate::check::AdmittedModel,
    exact: super::exact_ops::Exact<'_>,
) -> Result<BTreeMap<String, filament_exact::UnitId>, filament_exact::Stop> {
    let mut units = BTreeMap::new();
    for unit in &model.units {
        if let Some(key) = crate::check::assemble::package_unit_key(model, unit, exact)? {
            units.insert(unit.name.clone(), filament_exact::UnitId::Declared(key));
        }
    }
    Ok(units)
}

/// The units a type of `model` resolves its `unit` against: `declared`, the
/// compiling unit's own units, then the units the package's document declares
/// for the names the compiling unit leaves free (FR-505-AC-7, AC-9).
pub(crate) fn package_unit_ids(
    declared: &BTreeMap<String, filament_exact::UnitId>,
    model: &crate::check::AdmittedModel,
    exact: super::exact_ops::Exact<'_>,
) -> Result<BTreeMap<String, filament_exact::UnitId>, filament_exact::Stop> {
    let mut units = declared.clone();
    for (name, id) in model_unit_ids(model, exact)? {
        units.entry(name).or_insert(id);
    }
    Ok(units)
}

/// The units `graph` declares by their declared name (FSpec FR-142
/// "Quantity type reference": the unit namespace `Quantity<u>` looks up).
pub(crate) fn declared_unit_ids(
    graph: &filament_semantic_value::unit::UnitGraph,
    packages: &[filament_exact::UnitId],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<BTreeMap<String, filament_exact::UnitId>, filament_exact::Stop> {
    let declared = filament_semantic_value::quantity::UnitTable::declared(graph, bounds, storage)?;
    Ok(unit_ids_by_name(graph, &declared, packages))
}

/// Whether an untyped member is a field or an operation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum UntypedKind {
    /// A field.
    Field,
    /// An operation, untyped in a parameter or its result.
    Operation,
}

/// A member of a model's object type declared with no checked type: a bare
/// native `Text`, `Rational` or `Decimal` (FR-056-AC-43). It is admitted, and
/// refused where a clause or an input names it.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct UntypedMember {
    /// The declaring object type.
    pub owner: filament_exact::EffectiveId,
    /// The declaring object type's name.
    pub owner_name: String,
    /// The member name.
    pub name: String,
    /// Field or operation.
    pub kind: UntypedKind,
    /// Where its type reference is written.
    pub locus: String,
    /// For an operation, each parameter of no checked type and its locus.
    pub parameters: Vec<(String, String)>,
}

impl ScopeIndex {
    /// This index copied under `bounds` and `storage`.
    fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let mut types = BTreeMap::new();
        for (name, bound) in &self.types {
            let mut copies = Vec::with_capacity(bound.len());
            for value_type in bound {
                copies.push(value_type.checked_copy(bounds, storage)?);
            }
            types.insert(name.clone(), copies);
        }
        Ok(Self {
            types,
            enum_members: self.enum_members.clone(),
            model_operations: self.model_operations.clone(),
            enum_shapes: self.enum_shapes.clone(),
            object_types: self.object_types.clone(),
            enum_member_index: self.enum_member_index.clone(),
            variant_cases: self.variant_cases.clone(),
            variant_shapes: self.variant_shapes.clone(),
            bare_cases: self.bare_cases.clone(),
            protocols: self.protocols.clone(),
            units: self.units.clone(),
        })
    }

    fn new(
        types: &TypeEnvironment,
        enums: &[EnumBinding],
        aliases: Vec<(String, ValueType)>,
        model_operations: &[String],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let mut index = Self::default();
        for (alias, value_type) in aliases {
            index.named_type(&alias, value_type);
        }
        for declaration in types.composites() {
            index.named_type(declaration.name(), ValueType::Composite(declaration.key()));
        }
        for (position, binding) in enums.iter().enumerate() {
            index.named_type(&binding.name, ValueType::Enum(binding.shape()));
            for member in &binding.members {
                index
                    .enum_member_index
                    .record(member.clone(), bounds, storage)?;
            }
            let cases = index.enum_members.entry(binding.name.clone()).or_default();
            for (member, value) in binding.members.iter().enumerate() {
                cases
                    .entry(value.case().to_owned())
                    .or_default()
                    .push((position, member));
            }
        }
        for declaration in types.object_types() {
            index.named_type(declaration.name(), ValueType::Reference(declaration.key()));
            index
                .object_types
                .entry(declaration.name().to_owned())
                .or_insert(declaration.key());
        }
        // Filtered from the whole index, as `check_equality_in` once did
        // per equality, so each shape's table is the same one it built.
        for (position, binding) in enums.iter().enumerate() {
            let shape = binding.shape();
            if !index.enum_shapes.contains_key(&shape) {
                let members =
                    index
                        .enum_member_index
                        .filtered(shape.variants().cloned(), bounds, storage)?;
                index.enum_shapes.insert(shape, (position, members));
            }
        }
        index.model_operations = model_operations.iter().cloned().collect();
        Ok(index)
    }

    /// Index `variant_types`: each type's name resolves to its enum shape
    /// and each `T::Case` to its runtime member (FR-360 item 4).
    fn variant_types(
        &mut self,
        variant_types: &[VariantTypeDeclaration],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(), filament_exact::Stop> {
        for (position, declared) in variant_types.iter().enumerate() {
            let shape = declared.shape();
            self.named_type(declared.name(), ValueType::Enum(shape.clone()));
            self.variant_shapes.insert(shape, position);
            let cases = self
                .variant_cases
                .entry(declared.name().to_owned())
                .or_default();
            for (member, value) in declared.members().iter().enumerate() {
                cases.insert(value.case().to_owned(), (position, member));
                self.bare_cases.insert(value.case().to_owned());
                self.enum_member_index
                    .record(value.clone(), bounds, storage)?;
            }
        }
        Ok(())
    }

    fn named_type(&mut self, name: &str, value_type: ValueType) {
        self.types
            .entry(name.to_owned())
            .or_default()
            .push(value_type);
    }
}

impl Scope {
    /// A scope over these declarations, with its by-name lookups built once
    /// under `bounds` and `storage`.
    ///
    /// # Errors
    /// The kernel's stop when the lookups cannot be admitted.
    #[allow(
        clippy::too_many_arguments,
        reason = "the scope's declaration parts and the context its lookups are admitted under"
    )]
    pub(crate) fn new(
        types: TypeEnvironment,
        operations: OperationTable,
        enums: Vec<EnumBinding>,
        aliases: Vec<(String, ValueType)>,
        model_operations: Vec<String>,
        ieee_profile: Option<AdmittedIeeeProfile>,
        dispatch_operations: Vec<DispatchOperation>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let index = ScopeIndex::new(&types, &enums, aliases, &model_operations, bounds, storage)?;
        Ok(Self {
            decimal_literal_limits: DecimalLiteralLimits::default(),
            decimal_literal_total: fsl_foundation::tally::Tally::default(),
            types,
            model_records: ModelRecords::default(),
            unit_bounds: CompositeBounds::default(),
            signature_bounds: BTreeMap::new(),
            relationships: Relationships::default(),
            enums,
            variant_types: Vec::new(),
            untyped_members: Vec::new(),
            operations,
            ieee_profile,
            ieee_operation: false,
            integer_division: None,
            complete_value: false,
            facts: super::source_facts::SourceFactsCell::default(),
            authoring: None,
            known_populations: Vec::new(),
            clock_places: Vec::new(),
            clock_presence_places: Vec::new(),
            clock_reading: BTreeSet::new(),
            history_names: Vec::new(),
            complete_model: false,
            model_spellings: ModelSpellings::default(),
            source_owners: BTreeMap::new(),
            primary_source: None,
            own_aliases: BTreeSet::new(),
            model_aliases: BTreeMap::new(),
            model_ports: BTreeMap::new(),
            dispatch_operations,
            symmetric_objects: BTreeMap::new(),
            index,
            imports: BTreeMap::new(),
        })
    }

    /// The admitted operation declaration of `name` on its declaring type.
    pub(crate) fn operation_declaration(
        &self,
        declaring: filament_exact::EffectiveId,
        name: &str,
    ) -> Option<&filament_checked::model::operation::OperationDeclaration> {
        self.operations
            .declared_by(declaring)
            .iter()
            .find(|operation| operation.name() == name)
    }

    /// This scope's type environment with `composites` and `units` added,
    /// copied under `bounds` and `storage`: `None` when the environment
    /// refuses them beside its own (a duplicate key, or a different unit
    /// under one id).
    fn extended_types(
        &self,
        composites: Vec<filament_semantic_value::declaration::CompositeDeclaration>,
        units: filament_semantic_value::quantity::UnitTable,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<TypeEnvironment>, filament_exact::Stop> {
        use filament_semantic_value::declaration::EnvironmentError;
        match self.types.extended(
            composites,
            [],
            units,
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            bounds,
            storage,
        ) {
            Ok(types) => Ok(Some(types)),
            Err(EnvironmentError::Failure(_)) => Ok(None),
            Err(EnvironmentError::Stopped(stop)) => Err(stop),
        }
    }

    /// This temporal scope with the canonical opaque identity declarations.
    /// Their reserved types do not add authored name lookup entries. `None`
    /// when the declarations do not form or the environment refuses them.
    ///
    /// # Errors
    /// The kernel stop of copying the environment under `bounds` and
    /// `storage`.
    #[implements("FSpec-FR-322-AC-481", "FSpec-FR-828-AC-3")]
    pub(crate) fn with_step_identity_types(
        mut self,
        package: &str,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<Self>, filament_exact::Stop> {
        use filament_checked::node::StepIdentityField;
        let declarations = [
            StepIdentityField::Message,
            StepIdentityField::Delivery,
            StepIdentityField::Effect,
        ]
        .into_iter()
        .map(|kind| crate::check::step_read::identity_declaration(kind, package, bounds, storage))
        .collect::<Result<Vec<_>, _>>()?;
        // Reserved intrinsic types have no authored name lookup entries.
        let units = filament_semantic_value::quantity::UnitTable::default();
        let Some(types) = self.extended_types(declarations, units, bounds, storage)? else {
            return Ok(None);
        };
        self.types = types;
        Ok(Some(self))
    }

    /// This scope with a plan synthesis's plan value declared (FSpec
    /// FR-800): its `composites` and the `operations` enum, whose cases a
    /// qualified name `Alias::Op::case` reads. `None` when the type
    /// environment does not admit the composites beside its own.
    ///
    /// # Errors
    /// The kernel stop of copying the environment or indexing the enum
    /// under `bounds` and `storage`.
    pub(crate) fn with_plan_types(
        &self,
        composites: Vec<filament_semantic_value::declaration::CompositeDeclaration>,
        operations: EnumBinding,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<Self>, filament_exact::Stop> {
        let units = filament_semantic_value::quantity::UnitTable::default();
        let Some(types) = self.extended_types(composites, units, bounds, storage)? else {
            return Ok(None);
        };
        let mut scope = self.copied_over(types, bounds, storage)?;
        scope.add_plan_operations(operations, bounds, storage)?;
        Ok(Some(scope))
    }

    /// This scope copied under `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// The [`filament_exact::Stop`] of a copy.
    pub(crate) fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        self.copied_over(self.types.checked_copy(bounds, storage)?, bounds, storage)
    }

    /// This scope over `types`, every other part copied under `bounds` and
    /// `storage`.
    fn copied_over(
        &self,
        types: TypeEnvironment,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(Self {
            authoring: self.authoring.clone(),
            decimal_literal_limits: self.decimal_literal_limits,
            decimal_literal_total: self.decimal_literal_total.clone(),
            types,
            model_records: self.model_records.clone(),
            unit_bounds: self.unit_bounds.clone(),
            signature_bounds: self.signature_bounds.clone(),
            relationships: self.relationships.clone(),
            enums: self.enums.clone(),
            variant_types: self.variant_types.clone(),
            operations: self.operations.checked_copy(bounds, storage)?,
            ieee_profile: self.ieee_profile.clone(),
            ieee_operation: self.ieee_operation,
            integer_division: self.integer_division,
            complete_value: self.complete_value,
            facts: self.facts.clone(),
            known_populations: self.known_populations.clone(),
            clock_places: self.clock_places.clone(),
            clock_presence_places: self.clock_presence_places.clone(),
            clock_reading: self.clock_reading.clone(),
            history_names: self.history_names.clone(),
            complete_model: self.complete_model,
            model_spellings: self.model_spellings.checked_copy(bounds, storage)?,
            untyped_members: self.untyped_members.clone(),
            source_owners: self.source_owners.clone(),
            primary_source: self.primary_source.clone(),
            own_aliases: self.own_aliases.clone(),
            model_aliases: self.model_aliases.clone(),
            model_ports: self.model_ports.clone(),
            dispatch_operations: self
                .dispatch_operations
                .iter()
                .map(|operation| operation.checked_copy(bounds, storage))
                .collect::<Result<_, _>>()?,
            symmetric_objects: self.symmetric_objects.clone(),
            index: self.index.checked_copy(bounds, storage)?,
            imports: self.imports.clone(),
        })
    }

    /// Declare a plan synthesis's `operations` enum in this scope.
    fn add_plan_operations(
        &mut self,
        operations: EnumBinding,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(), filament_exact::Stop> {
        let position = self.enums.len();
        for member in &operations.members {
            self.index
                .enum_member_index
                .record(member.clone(), bounds, storage)?;
        }
        let cases = self
            .index
            .enum_members
            .entry(operations.name.clone())
            .or_default();
        for (member, value) in operations.members.iter().enumerate() {
            cases
                .entry(value.case().to_owned())
                .or_default()
                .push((position, member));
        }
        let shape = operations.shape();
        if !self.index.enum_shapes.contains_key(&shape) {
            let members = self.index.enum_member_index.filtered(
                shape.variants().cloned(),
                bounds,
                storage,
            )?;
            self.index.enum_shapes.insert(shape, (position, members));
        }
        self.enums.push(operations);
        Ok(())
    }

    /// Seal one generated plan union with the actual lowered declaration id
    /// under `bounds` and `storage`: `Ok(None)` when `handle` names no
    /// union the environment admits sealed this way.
    ///
    /// # Errors
    /// The kernel's stop.
    pub(crate) fn seal_plan_union(
        &mut self,
        handle: NodeKey,
        settled: NodeKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<()>, filament_exact::Stop> {
        let Some(declaration) = self.types.composite(&handle, bounds, storage)? else {
            return Ok(None);
        };
        let CompositeShape::Union(members) = declaration.shape() else {
            return Ok(None);
        };
        let mut bindings = Vec::new();
        for member in members {
            bindings.push(filament_exact::UnionMember::construct(
                settled.clone(),
                member.identifier().to_owned(),
                bounds,
                storage,
            )?);
        }
        match self
            .types
            .seal_union_verified(handle, settled, bindings, bounds, storage)
        {
            Ok(()) => Ok(Some(())),
            Err(filament_semantic_value::declaration::EnvironmentError::Stopped(stop)) => Err(stop),
            Err(filament_semantic_value::declaration::EnvironmentError::Failure(_)) => Ok(None),
        }
    }

    /// This scope with the object types the admitted models' `symmetric`
    /// populations cover (FR-150).
    pub(crate) fn with_symmetric_objects(
        mut self,
        symmetric_objects: BTreeMap<EffectiveId, DeclarationKey>,
    ) -> Self {
        self.symmetric_objects = symmetric_objects;
        self
    }

    /// FR-150: the `symmetric` population whose objects `value_type` is, or
    /// contains, a reference to: through `Option`, a collection's element, a
    /// record's field or a tuple's position. `None` when it reads no such
    /// population.
    pub(crate) fn symmetric_population_in(
        &self,
        value_type: &ValueType,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<&DeclarationKey>, filament_exact::Stop> {
        if self.symmetric_objects.is_empty() {
            return Ok(None);
        }
        let mut pending = vec![value_type];
        let mut seen = BTreeSet::new();
        while let Some(current) = pending.pop() {
            bounds.poll()?;
            match current {
                ValueType::Reference(object) => {
                    if let Some(population) = self.symmetric_objects.get(object) {
                        return Ok(Some(population));
                    }
                }
                ValueType::Option(payload) => pending.push(payload),
                ValueType::Collection(collection) => pending.push(collection.element()),
                ValueType::Map(map) => pending.push(map.values()),
                ValueType::Composite(key) if seen.insert(key.clone()) => {
                    match self
                        .types
                        .composite(key, bounds, storage)?
                        .map(|declaration| declaration.shape())
                    {
                        Some(CompositeShape::Record(fields)) => {
                            pending.extend(fields.iter().map(|field| field.value_type()));
                        }
                        Some(CompositeShape::Tuple(positions)) => pending.extend(positions.iter()),
                        Some(CompositeShape::Union(members)) => {
                            pending.extend(members.iter().flat_map(|member| member.positions()))
                        }
                        None => {}
                    }
                }
                _ => {}
            }
        }
        Ok(None)
    }

    /// This scope with `imports`, each admitted import by its qualifier.
    pub(crate) fn with_imports(mut self, imports: BTreeMap<String, super::AdmittedImport>) -> Self {
        self.imports = imports;
        self
    }

    pub(crate) fn with_integer_division(
        mut self,
        division: Option<filament_checked::integer_division::AdmittedIntegerDivision>,
    ) -> Self {
        self.integer_division = division;
        self
    }

    pub(crate) fn with_complete_value(mut self, complete_value: bool) -> Self {
        self.complete_value = complete_value;
        self
    }

    pub(crate) fn with_decimal_literal_limits(mut self, limits: DecimalLiteralLimits) -> Self {
        self.decimal_literal_limits = limits;
        self
    }

    pub(crate) fn with_clock_reading(mut self, names: BTreeSet<String>) -> Self {
        self.clock_reading = names;
        self
    }

    /// Whether `name` names a clock-reading declaration of the unit
    /// (FR-230), which has no function node.
    pub(crate) fn is_clock_reading(&self, name: &str) -> bool {
        self.clock_reading.contains(name)
    }

    /// The clock places of `models`, which `ref(p)` may name.
    #[must_use]
    pub(crate) fn with_clock_places(mut self, models: &[super::AdmittedModel]) -> Self {
        self.clock_places = models
            .iter()
            .flat_map(|model| super::AdmittedModel::clock_places(model).iter())
            .map(|place| (place.owner.clone(), place.path.clone(), None))
            .collect();
        self
    }

    /// Attach the structural keys S3 assigns to timed models' clock
    /// places, in their time-source and place order (FSpec FR-322).
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`](filament_exact::Stop) of matching a time source's model or minting a
    /// place key under `bounds` and `storage`.
    pub(crate) fn with_clock_place_keys(
        mut self,
        models: &[super::AdmittedModel],
        time_sources: &[super::temporal_clause::ModelTimeSource],
        package_name: &str,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let exact = super::exact_ops::Exact::new(bounds, storage);
        let mut ordinal = 0_u64;
        let mut keys = Vec::new();
        for source in time_sources {
            let Some(model) = super::temporal_clause::timed::timed_model_of(source, models, exact)?
            else {
                continue;
            };
            self.clock_presence_places
                .extend(super::timed_model::presence_places(
                    &super::timed_model::clock_fields(model),
                ));
            for place in super::AdmittedModel::clock_places(model) {
                let key = super::clock_place_node_key(package_name, ordinal, bounds, storage)?;
                ordinal = ordinal.saturating_add(1);
                keys.push((place.owner.clone(), place.path.clone(), key));
            }
        }
        for (owner, path, key) in keys {
            if let Some(place) =
                self.clock_places
                    .iter_mut()
                    .find(|(candidate, candidate_path, _)| {
                        *candidate == owner && *candidate_path == path
                    })
            {
                place.2 = Some(key);
            }
        }
        Ok(self)
    }

    pub(crate) fn with_known_populations(mut self, names: Vec<String>) -> Self {
        self.known_populations = names;
        self
    }

    pub(crate) fn with_history_names(mut self, names: Vec<String>) -> Self {
        self.history_names = names;
        self
    }

    /// This scope with the unit bounds on the slots of `models`' records and
    /// tuples.
    pub(crate) fn with_unit_bounds(
        mut self,
        models: &[AdmittedModel],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let packages: Vec<_> = models
            .iter()
            .filter_map(AdmittedModel::records_with_unit_bounds)
            .collect();
        self.unit_bounds =
            CompositeBounds::of_records(packages.iter().map(Vec::as_slice), bounds, storage)?;
        Ok(self)
    }

    /// The unit bounds a source position typed `form` holds: those of the
    /// model alias it names, directly or as the element of a collection or
    /// the payload of an option, empty for any other type (FSpec FR-154-AC-31).
    #[implements("FSpec-FR-154-AC-31")]
    pub(crate) fn form_bounds(&self, form: &fsl_forms::TypeForm) -> Vec<MemberBound> {
        self.form_bounds_by(form, |name| self.alias_declaration(name))
    }

    fn form_bounds_by(
        &self,
        form: &fsl_forms::TypeForm,
        alias_declaration: impl Fn(&str) -> Option<crate::value::member::TypeArgumentAlias>,
    ) -> Vec<MemberBound> {
        use fsl_forms::{BuiltinType, TypeFormHead};
        let mut bounds = Vec::new();
        let mut pending = vec![form];
        while let Some(form) = pending.pop() {
            match &form.head {
                TypeFormHead::Name(name) if form.arguments.is_empty() => {
                    bounds.extend(
                        alias_declaration(&name.name)
                            .map(|alias| self.unit_bounds.alias_bounds(&alias.node).to_vec())
                            .unwrap_or_default(),
                    );
                }
                // A sequence, set, bag, ordered set or option holds elements
                // or a payload of its argument's type.
                TypeFormHead::Collection(_) | TypeFormHead::Builtin(BuiltinType::Option) => {
                    pending.extend(&form.arguments);
                }
                TypeFormHead::Builtin(BuiltinType::Map) => {
                    if let Some(values) = form.arguments.get(1) {
                        pending.push(values);
                    }
                }
                _ => {}
            }
        }
        bounds
    }

    /// This scope with the alias bounds of each source function's
    /// parameters and result.
    pub(crate) fn with_signature_bounds(
        mut self,
        bounds: BTreeMap<String, SignatureBounds>,
    ) -> Self {
        self.signature_bounds = bounds;
        self
    }

    /// The alias bounds of the function `name`'s parameters and result.
    pub(crate) fn signature_bounds(&self, name: &str) -> Option<&SignatureBounds> {
        self.signature_bounds.get(name)
    }

    /// The unit bounds on the quantities the field member `field` holds.
    pub(crate) fn field_bounds(&self, field: &str) -> &[MemberBound] {
        self.unit_bounds.field_bounds(field)
    }

    /// The unit bounds on the quantities the operation parameter `parameter`
    /// holds.
    pub(crate) fn parameter_bounds(&self, parameter: &str) -> &[MemberBound] {
        self.unit_bounds.parameter_bounds(parameter)
    }

    /// The unit bounds on the slots of the composite `declaration`.
    pub(crate) fn slot_bounds(&self, declaration: &filament_exact::NodeKey) -> &[MemberBound] {
        self.unit_bounds.slot_bounds(declaration)
    }

    /// This scope with where its record values keep the fields their
    /// ancestors name.
    pub(crate) fn with_model_records(mut self, model_records: ModelRecords) -> Self {
        self.model_records = model_records;
        self
    }

    /// This scope with the relationship ends a receiver type navigates.
    pub(crate) fn with_relationships(mut self, relationships: Relationships) -> Self {
        self.relationships = relationships;
        self
    }

    /// The relationship ends a receiver type navigates (FR-363).
    pub(crate) fn relationships(&self) -> &Relationships {
        &self.relationships
    }

    /// This scope with the admitted models' variant types.
    pub(crate) fn with_untyped_members(mut self, untyped: Vec<UntypedMember>) -> Self {
        self.untyped_members = untyped;
        self
    }

    /// The member `name` of kind `kind` that `owner` declares with no checked
    /// type.
    pub(crate) fn untyped_member(
        &self,
        owner: &filament_exact::EffectiveId,
        name: &str,
        kind: UntypedKind,
    ) -> Option<&UntypedMember> {
        self.untyped_member_while(owner, name, kind, || true)
    }

    pub(crate) fn untyped_member_while(
        &self,
        owner: &filament_exact::EffectiveId,
        name: &str,
        kind: UntypedKind,
        mut before: impl FnMut() -> bool,
    ) -> Option<&UntypedMember> {
        self.untyped_members
            .iter()
            .take_while(|_| before())
            .find(|member| member.kind == kind && &member.owner == owner && member.name == name)
    }

    /// This scope with the admitted models' variant types indexed under
    /// `bounds` and `storage`.
    ///
    /// # Errors
    /// The kernel's stop when the index cannot be admitted.
    pub(crate) fn with_variant_types(
        mut self,
        variant_types: Vec<VariantTypeDeclaration>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        self.index.variant_types(&variant_types, bounds, storage)?;
        self.variant_types = variant_types;
        Ok(self)
    }

    /// This scope with each unit's model aliases, through which a
    /// package-owned type name `M::T` written in that unit resolves (FR-480
    /// "Selections and imports").
    pub(crate) fn with_model_spellings(mut self, spellings: ModelSpellings) -> Self {
        self.model_spellings = spellings;
        self
    }

    /// This scope with the source unit of each top-level declaration, by
    /// declared name.
    pub(crate) fn with_source_owners(
        mut self,
        source_owners: BTreeMap<String, RawSourceRef>,
    ) -> Self {
        self.source_owners = source_owners;
        self
    }

    /// The source unit declaring the top-level declaration `name`, `None`
    /// for the primary unit.
    /// This scope with the unit's own alias names and its model alias types,
    /// the two kinds of named type argument that carry an alias (FSpec FR-322).
    pub(crate) fn with_type_argument_aliases(
        mut self,
        own: BTreeSet<String>,
        model: BTreeMap<String, crate::value::member::TypeArgumentAlias>,
    ) -> Self {
        self.own_aliases = own;
        self.model_aliases = model;
        self
    }

    /// This scope with its primary source unit.
    pub(crate) fn with_primary_source(mut self, source: RawSourceRef) -> Self {
        self.primary_source = Some(source);
        self
    }

    pub(crate) fn source_of(&self, name: &str) -> Option<&RawSourceRef> {
        self.source_owners.get(name)
    }

    /// The model of `models` that the unit declaring the top-level
    /// declaration `name` reads its model alias `alias` as (FR-480
    /// "Selections and imports").
    pub(crate) fn declared_model<'m>(
        &self,
        models: &'m [super::lowering::AdmittedModel],
        name: &str,
        alias: &str,
    ) -> Option<&'m super::lowering::AdmittedModel> {
        self.model_spellings
            .model(models, self.source_of(name), alias)
    }

    /// This scope as the unit declaring the top-level declaration `name`
    /// reads its type names.
    pub(crate) fn for_declaration<'a>(
        &'a self,
        name: &str,
        exact: super::exact_ops::Exact<'a>,
    ) -> SourceScope<'a> {
        self.in_source(self.source_of(name), exact)
    }

    pub(crate) fn with_complete_model(mut self, complete_model: bool) -> Self {
        self.complete_model = complete_model;
        self
    }

    /// This scope with the selected models' typed Port declarations, by
    /// package identity and source artifact name.
    pub(crate) fn with_model_ports(
        mut self,
        ports: BTreeMap<(String, String), (DeclarationKey, EffectiveId)>,
    ) -> Self {
        self.model_ports = ports;
        self
    }

    /// Each unit's model aliases bound to their packages.
    pub(crate) fn model_spellings(&self) -> &ModelSpellings {
        &self.model_spellings
    }

    /// The declaration key of the type alias `written` names, when the unit's
    /// own source or a selected model declares one (FSpec FR-322 "Named type
    /// arguments"): a model alias type is its declaration, the unit's own
    /// alias its qualified name beneath its source unit's identity, and a
    /// model scalar names none.
    pub(crate) fn alias_declaration(
        &self,
        written: &str,
    ) -> Option<crate::value::member::TypeArgumentAlias> {
        if let Some(alias) = self.model_aliases.get(written) {
            return Some(alias.clone());
        }
        if !self.own_aliases.contains(written) {
            return None;
        }
        let identity = self
            .source_owners
            .get(written)
            .or(self.primary_source.as_ref())?
            .identity();
        let path = written.split("::").collect::<Vec<_>>().join("/");
        Some(crate::value::member::TypeArgumentAlias {
            package: identity.to_owned(),
            node: format!("ix://{identity}/{path}"),
        })
    }

    /// The source unit of each top-level declaration, by declared name.
    pub(crate) fn source_owners(&self) -> &BTreeMap<String, RawSourceRef> {
        &self.source_owners
    }

    /// This scope with the unit's admitted dimension and unit declarations
    /// (FR-091): every unit of `graph` joins the type environment's unit
    /// table, so a quantity of it types and lowers (FR-094), and is named by
    /// its declared name for a quantity literal (FR-185). An empty graph
    /// leaves the scope unchanged.
    ///
    /// A unit the table already holds under an id keeps its held entry: the
    /// package's aggregate table (cross-unit equivalences applied) is the
    /// one the scope was admitted with.
    ///
    /// # Errors
    /// The kernel stop of copying the unit table under `bounds` and
    /// `storage`.
    pub(crate) fn with_declared_units(
        mut self,
        graph: &filament_semantic_value::unit::UnitGraph,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> filament_semantic_value::declaration::Admission<Self> {
        if graph.units().next().is_none() {
            return Ok(self);
        }
        let declared =
            filament_semantic_value::quantity::UnitTable::declared(graph, bounds, storage)?;
        let packages = self.model_spellings.package_unit_ids();
        self.index
            .units
            .extend(unit_ids_by_name(graph, &declared, &packages));
        let mut units = self.types.units().checked_copy(bounds, storage)?;
        units.append(declared);
        self.types = std::mem::take(&mut self.types).with_units(units);
        Ok(self)
    }

    /// The unit `name`, written in the source unit `source`, names as a
    /// quantity's unit id: a declared unit of the unit, or `Alias::unit` of
    /// the admitted package its model alias selects.
    pub(crate) fn unit_named(
        &self,
        source: Option<&RawSourceRef>,
        name: &str,
    ) -> Option<filament_exact::UnitId> {
        match self.model_spellings.spelled(source, name) {
            Spelled::Model(_) => self.model_spellings.unit(source, name),
            Spelled::Other => self.index.units.get(name).cloned(),
        }
    }

    /// The selected packages that declare a unit of the bare name `name`,
    /// for the unresolved-unit-name diagnostic.
    pub(crate) fn unit_packages(&self, source: Option<&RawSourceRef>, name: &str) -> Vec<String> {
        self.model_spellings.declaring_packages(source, name)
    }

    /// This scope with the unit's protocol declarations named `names`, in
    /// declaration order (FR-218). A name declared twice keeps its first.
    pub(crate) fn with_protocols<'n>(mut self, names: impl IntoIterator<Item = &'n str>) -> Self {
        for (position, name) in names.into_iter().enumerate() {
            self.index
                .protocols
                .entry(name.to_owned())
                .or_insert(position);
        }
        self
    }

    /// The index of the unit's protocol declaration written `name`.
    pub(crate) fn protocol_named(&self, name: &str) -> Option<usize> {
        self.index.protocols.get(name).copied()
    }

    /// Every name a type of the unit binds, in name order.
    pub(crate) fn type_names(&self) -> impl Iterator<Item = &str> {
        self.index.types.keys().map(String::as_str)
    }

    /// Whether `name` is a declared type or enum of the unit, which a
    /// protocol reference cannot name (FR-218).
    pub(crate) fn declares_type(&self, name: &str) -> bool {
        self.index.types.contains_key(name)
    }

    /// The checked graph of the admitted import exporting `callee`, where an
    /// imported call to that structural function identity is evaluated.
    pub fn imported_graph(
        &self,
        callee: &filament_exact::NodeKey,
    ) -> Option<&super::SourceCheckedGraph> {
        self.imports
            .values()
            .find(|import| import.view.exports().any(|(_, node)| node == callee))
            .map(|import| import.graph.as_ref())
    }

    /// The admitted import whose qualifier is `qualifier`.
    pub(crate) fn imported<'a>(&'a self, qualifier: &str) -> Option<&'a super::AdmittedImport> {
        self.imports.get(qualifier)
    }

    pub(crate) fn imported_for_source<'a>(
        &'a self,
        source: Option<&fsl_foundation::source::provenance::RawSourceRef>,
        qualifier: &str,
    ) -> Option<&'a super::AdmittedImport> {
        match source {
            Some(source) => self.imports.get(&source_import_key(source, qualifier)),
            None => self.imported(qualifier),
        }
    }

    /// Every admitted import, for typed consumers that resolve declarations
    /// by their selected model identity rather than the library alias.
    pub(crate) fn imported_packages(&self) -> impl Iterator<Item = &super::AdmittedImport> {
        let mut seen = BTreeSet::new();
        self.imports
            .values()
            .filter(move |import| seen.insert(import.identity.as_str()))
    }

    /// This scope as the source unit `source` (the primary unit when `None`)
    /// reads its type names.
    pub(crate) fn in_source<'a>(
        &'a self,
        source: Option<&'a RawSourceRef>,
        exact: super::exact_ops::Exact<'a>,
    ) -> SourceScope<'a> {
        SourceScope {
            scope: self,
            source,
            domain_owner: None,
            exact,
        }
    }

    /// Every type `name`, written in the source unit `source`, binds -- an
    /// alias, composite, enum or object type -- in resolution order. Empty
    /// when `name` binds no type.
    pub(crate) fn named_types(&self, source: Option<&RawSourceRef>, name: &str) -> &[ValueType] {
        self.model_spellings.types(source, name, &self.index.types)
    }

    /// Every enum member the qualified name `name` (`E::m`) names, with its
    /// binding. A case is an identifier, so the last `::` separates the
    /// enum's name from the case.
    pub(crate) fn enum_members_named(
        &self,
        name: &str,
    ) -> impl Iterator<Item = (&EnumBinding, &EnumValue)> {
        name.rsplit_once("::")
            .and_then(|(enum_name, case)| self.index.enum_members.get(enum_name)?.get(case))
            .into_iter()
            .flatten()
            .filter_map(|&(binding, member)| {
                let binding = self.enums.get(binding)?;
                Some((binding, binding.members.get(member)?))
            })
    }

    /// The admitted models' variant types, ascending by effective identity.
    pub fn variant_types(&self) -> &[VariantTypeDeclaration] {
        &self.variant_types
    }

    /// The variant type whose effective identity is `key`.
    pub fn variant_type(&self, key: EffectiveId) -> Option<&VariantTypeDeclaration> {
        self.variant_types
            .iter()
            .find(|declared| declared.key() == key)
    }

    /// Whether `name` is the name of an enum of the unit.
    pub(crate) fn names_enum(&self, name: &str) -> bool {
        self.index.enum_members.contains_key(name)
    }

    /// The package's admitted enum declarations, in declaration order.
    pub fn enums(&self) -> &[EnumBinding] {
        &self.enums
    }

    /// Whether `shape` is the enum shape of a variant type.
    pub(crate) fn is_variant_shape(&self, shape: &EnumShape) -> bool {
        self.index.variant_shapes.contains_key(shape)
    }

    /// The variant type whose enum shape is `shape`.
    pub(crate) fn variant_type_of(&self, shape: &EnumShape) -> Option<&VariantTypeDeclaration> {
        self.variant_types
            .get(*self.index.variant_shapes.get(shape)?)
    }

    /// The variant type `name`, written in the source unit `source`, names,
    /// when it is a variant type name.
    pub(crate) fn variant_type_named(
        &self,
        source: Option<&RawSourceRef>,
        name: &str,
    ) -> Option<&VariantTypeDeclaration> {
        match self.model_spellings.spelled(source, name) {
            Spelled::Model(found) => self.variant_type(found?.variant.clone()?),
            Spelled::Other => {
                let (position, _) = *self.index.variant_cases.get(name)?.values().next()?;
                self.variant_types.get(position)
            }
        }
    }

    /// Whether `name` is the case name of some variant type.
    pub(crate) fn is_variant_case_name(&self, name: &str) -> bool {
        self.index.bare_cases.contains(name)
    }

    /// The first enum binding whose shape is `shape`.
    pub(crate) fn enum_binding_of(&self, shape: &EnumShape) -> Option<&EnumBinding> {
        self.enums.get(self.index.enum_shapes.get(shape)?.0)
    }

    /// The member index holding exactly `shape`'s members (SR-511 M2),
    /// shared, not copied, when `shape` is a declared enum's.
    pub(crate) fn enum_members_of(
        &self,
        shape: &EnumShape,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<EnumMemberIndex, filament_exact::Stop> {
        match self.index.enum_shapes.get(shape) {
            Some((_, members)) => Ok(members.clone()),
            None => {
                self.index
                    .enum_member_index
                    .filtered(shape.variants().cloned(), bounds, storage)
            }
        }
    }

    /// The object type `name`, written in the source unit `source`, names,
    /// by its effective identity.
    pub(crate) fn object_type_named(
        &self,
        source: Option<&RawSourceRef>,
        name: &str,
    ) -> Option<EffectiveId> {
        match self.model_spellings.spelled(source, name) {
            Spelled::Model(found) => found?.object.clone(),
            // A source object type is seen in the unit that declares it only.
            Spelled::Other if self.model_spellings.is_source_type(name) => None,
            Spelled::Other => self.index.object_types.get(name).cloned(),
        }
    }

    /// The declared spelling of an object type, using a package model name
    /// rather than an import alias or the identity node's final segment.
    #[implements("FR-363-AC-9")]
    pub(crate) fn object_type_name(
        &self,
        source: Option<&RawSourceRef>,
        object: &EffectiveId,
    ) -> Option<String> {
        self.model_spellings
            .object_type_name(source, object)
            .or_else(|| {
                self.index
                    .object_types
                    .iter()
                    .find_map(|(name, candidate)| (candidate == object).then(|| name.clone()))
            })
    }

    /// ADR-013 T-6 (last sentence): the checked `VariantId -> EnumValue`
    /// index `TypeEnvironment::check_equality_in`'s `Enum` schedule needs to
    /// evaluate a comparison later, and `value::expression::evaluate::Machine`
    /// needs for `OrderedKind::Enums` -- `TypeEnvironment` itself holds no
    /// enum declarations (those are the scope's own enum bindings, ADR-011
    /// §6.1's own module split). Built once with the scope.
    pub fn enum_member_index(&self) -> &EnumMemberIndex {
        &self.index.enum_member_index
    }

    /// Whether `name` is a declared model operation.
    pub(crate) fn declares_model_operation(&self, name: &str) -> bool {
        self.index.model_operations.contains(name)
    }

    /// The package's composite and object type declarations.
    pub fn types(&self) -> &TypeEnvironment {
        &self.types
    }

    /// Seal every declared union under the checked node id of its type
    /// node, `nodes` mapping each declaration to its node (FR-319): each
    /// member is bound to its FSpec FR-441 key over that node id, minted
    /// here once, so the `VariantId` to (union, member, position) index the
    /// type environment keeps is built exactly once and no other stage
    /// derives it. Lowering produced `nodes`; a union it left out is an
    /// internal fault.
    pub(crate) fn seal_unions(
        &mut self,
        nodes: &BTreeMap<filament_exact::NodeKey, filament_exact::NodeKey>,
        exec: &super::stage_exec::StageExec,
    ) -> Result<(), SemanticCheckRefusal> {
        let location =
            Location::root(filament_semantic_value::location::ExpressionOwner::Expression);
        let stopped =
            |stop: filament_exact::Stop| super::stage_exec::stop_refusal(&location, &stop);
        let fault = |invariant: &'static str| SemanticCheckRefusal {
            location: location.clone(),
            cause: Box::new(CheckCause::InternalFault(Box::new(
                super::refusal::KeyFault::StageFault(
                    filament_semantic_value::catalog::InternalFault::new("S3", invariant),
                ),
            ))),
        };
        let unions: Vec<(filament_exact::NodeKey, Vec<String>)> = self
            .types
            .composites()
            .filter_map(|declaration| match declaration.shape() {
                CompositeShape::Union(members) => Some((
                    declaration.key(),
                    members
                        .iter()
                        .map(|member| member.identifier().to_owned())
                        .collect(),
                )),
                CompositeShape::Record(_) | CompositeShape::Tuple(_) => None,
            })
            .collect();
        for (handle, members) in unions {
            let node = nodes
                .get(&handle)
                .ok_or_else(|| fault("union-node-missing"))?;
            let mut bindings = Vec::with_capacity(members.len());
            for member in members {
                let binding = filament_exact::UnionMember::construct(
                    node.clone(),
                    member,
                    exec.bounds(),
                    exec.storage(),
                )
                .map_err(|stop| match stop {
                    filament_exact::Stop::Semantic(_) => fault("union-empty-member"),
                    stop => stopped(stop),
                })?;
                bindings.push(binding);
            }
            self.types
                .seal_union_verified(
                    handle,
                    node.clone(),
                    bindings,
                    exec.bounds(),
                    exec.storage(),
                )
                .map_err(|error| match error {
                    filament_semantic_value::declaration::EnvironmentError::Failure(_) => {
                        fault("union-seal")
                    }
                    filament_semantic_value::declaration::EnvironmentError::Stopped(stop) => {
                        stopped(stop)
                    }
                })?;
        }
        Ok(())
    }

    /// Whether a value of `value_type` holds an event type anywhere inside
    /// it: FR-208 gives an event type no equality, so none compares one.
    pub(crate) fn reaches_event(
        &self,
        value_type: &ValueType,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<bool, filament_exact::Stop> {
        if self.model_records.events.is_empty() {
            return Ok(false);
        }
        reaches_leaf(
            value_type,
            |leaf| {
                matches!(
                    leaf,
                    ValueType::Composite(declaration)
                        if self.model_records.events.contains(declaration)
                )
            },
            |declaration| self.composite_members(declaration, bounds, storage),
        )
    }

    /// Whether a value type contains an IEEE float directly or through an
    /// option, collection, map value, or declared composite field.
    pub(crate) fn reaches_float(
        &self,
        value_type: &ValueType,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<bool, filament_exact::Stop> {
        reaches_leaf(
            value_type,
            |leaf| matches!(leaf, ValueType::Float(_)),
            |declaration| self.composite_members(declaration, bounds, storage),
        )
    }

    /// The types a declared composite holds: a record's fields, a tuple's
    /// positions or every position of a union's members.
    fn composite_members(
        &self,
        declaration: &filament_exact::NodeKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Vec<&ValueType>, filament_exact::Stop> {
        let declaration = self.types.composite(declaration, bounds, storage)?;
        Ok(match declaration.map(|declaration| declaration.shape()) {
            Some(CompositeShape::Record(fields)) => {
                fields.iter().map(FieldDeclaration::value_type).collect()
            }
            Some(CompositeShape::Tuple(positions)) => positions.iter().collect(),
            Some(CompositeShape::Union(members)) => members
                .iter()
                .flat_map(|member| member.positions())
                .collect(),
            None => Vec::new(),
        })
    }

    /// The position, in the record `declaration`'s own fields, of the field
    /// `field` names (FR-359 item 2): found in the value's own declaration by
    /// the field's identity, never by a position computed from the record
    /// the read was typed at. `None` when the declaration is no record or
    /// holds no such field.
    pub fn record_slot(
        &self,
        declaration: &filament_exact::NodeKey,
        field: &RecordField,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<usize>, filament_exact::Stop> {
        let Some(CompositeShape::Record(fields)) = self
            .types
            .composite(declaration, bounds, storage)?
            .map(|declaration| declaration.shape())
        else {
            return Ok(None);
        };
        let name = self.model_records.own_name(declaration.clone(), field);
        Ok(fields.iter().position(|candidate| candidate.name() == name))
    }

    pub(crate) fn tuple_data_position(
        &self,
        declaration: &filament_exact::NodeKey,
        position: usize,
    ) -> Option<usize> {
        self.model_records
            .tuple_positions
            .get(declaration)
            .map_or(Some(position), |positions| {
                positions.get(position).copied().flatten()
            })
    }

    /// The package's model object types' declared operations (FR-103).
    pub fn operations(&self) -> &OperationTable {
        &self.operations
    }

    /// The package's admitted IEEE profile, if it selects one.
    pub fn ieee_profile(&self) -> Option<&AdmittedIeeeProfile> {
        self.ieee_profile.as_ref()
    }

    /// The admitted policy selected by this package's declared-float trigger.
    /// An available policy alone does not select a row for a float-free package.
    pub fn ieee_profile_selection(&self) -> Option<&AdmittedIeeeProfile> {
        self.ieee_profile.as_ref().filter(|_| self.ieee_operation)
    }

    /// Select the catalog's IEEE policy when a resolved declaration contains
    /// a float, including unused fields and nested option/collection types.
    pub(crate) fn select_declared_ieee_profile(
        &mut self,
        signatures: &[Signature],
        has_ieee_literal: bool,
    ) -> Result<(), SemanticCheckRefusal> {
        let mut declared: Vec<&ValueType> = self.index.types.values().flatten().collect();
        for signature in signatures {
            declared.extend(signature.parameters.iter().map(|(_, ty)| ty));
            declared.push(&signature.result);
        }
        for declaration in self.types.composites() {
            match declaration.shape() {
                CompositeShape::Record(fields) => {
                    declared.extend(fields.iter().map(FieldDeclaration::value_type));
                }
                CompositeShape::Tuple(positions) => declared.extend(positions),
                CompositeShape::Union(members) => {
                    declared.extend(members.iter().flat_map(|member| member.positions()));
                }
            }
        }
        declared.extend(self.types.object_types().flat_map(|declaration| {
            declaration
                .attributes()
                .iter()
                .map(FieldDeclaration::value_type)
        }));
        let has_float = has_ieee_literal || declared.into_iter().any(holds_float);
        self.ieee_operation = has_float;
        if has_float && self.ieee_profile.is_none() {
            let definition = DefinitionRole::IeeeProfile.reference();
            self.ieee_profile = Some(admit_ieee_profile(&[definition], &[]).map_err(|cause| {
                SemanticCheckRefusal {
                    location: Location::root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::IeeeProfileAdmission(cause),
                    ))),
                }
            })?);
        }
        Ok(())
    }

    /// The package's FR-151 dispatch operations, indexed by a checked
    /// `NodeKind::Dispatch`'s `operation`.
    pub fn dispatch_operations(&self) -> &[DispatchOperation] {
        &self.dispatch_operations
    }

    /// Build the bounded, source-free scope view consumed by evaluators.
    #[implements("FR-359-AC-2")]
    pub fn scope_view(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<filament_checked::model::scope::CheckedScopeView, filament_exact::Stop> {
        use filament_checked::construct;

        let enums = self
            .enums
            .iter()
            .map(|binding| {
                construct::checked_enum_binding(
                    binding.name.clone(),
                    binding.declaration.declaration().key(),
                    binding.declaration.declaration().is_ordered(),
                    binding.members.clone(),
                )
            })
            .collect();
        let variant_types = self
            .variant_types
            .iter()
            .map(|variant| {
                let cases = variant
                    .cases()
                    .iter()
                    .map(|case| {
                        construct::checked_variant_case(
                            case.key(),
                            case.name().to_owned(),
                            case.variant(),
                        )
                    })
                    .collect();
                construct::checked_variant_type(
                    variant.key(),
                    variant.name().to_owned(),
                    variant.declaration().clone(),
                    variant.node(),
                    cases,
                )
            })
            .collect();

        let mut record_slots = BTreeMap::new();
        for value_type in self.types.composites() {
            let declaration = value_type.key();
            if matches!(value_type.shape(), CompositeShape::Union(_)) {
                continue;
            }

            // Visit only this declaration and its admitted ancestors. Scanning
            // every pair of composites made even unrelated record declarations
            // quadratic to project into the evaluator scope.
            let mut pending = vec![declaration.clone()];
            let mut visited = BTreeSet::new();
            while let Some(read_declaration) = pending.pop() {
                if !visited.insert(read_declaration.clone()) {
                    continue;
                }
                let Some(read_type) = self.types.composite(&read_declaration, bounds, storage)?
                else {
                    continue;
                };
                if let CompositeShape::Record(fields) = read_type.shape() {
                    for field in fields {
                        let field = RecordField::new(read_declaration.clone(), field.name());
                        if let Some(slot) =
                            self.record_slot(&declaration, &field, bounds, storage)?
                        {
                            record_slots.insert((declaration.clone(), field), slot);
                        }
                    }
                }
                pending.extend(read_type.supertypes().iter().cloned());
            }
        }
        let dispatch_operations = self
            .dispatch_operations
            .iter()
            .map(|operation| operation.checked_copy(bounds, storage))
            .collect::<Result<Vec<_>, _>>()?;
        // FR-400 "Imported graphs": once per library, in qualifier order,
        // each sharing the imported record's own checked graph.
        let imports = self
            .imported_packages()
            .map(|import| {
                construct::imported_graph(
                    std::sync::Arc::clone(import.graph.checked()),
                    import
                        .view
                        .exports()
                        .map(|(_, node)| node.clone())
                        .collect(),
                )
            })
            .collect();
        Ok(construct::checked_scope_view(
            self.types.checked_copy(bounds, storage)?,
            variant_types,
            enums,
            self.operations.checked_copy(bounds, storage)?,
            record_slots,
            self.ieee_profile.is_some(),
            self.enum_member_index().clone(),
            dispatch_operations,
            imports,
        ))
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod scope_view_tests {
    use super::*;
    use filament_exact::PathSegment;
    use filament_semantic_value::declaration::{CompositeDeclaration, FieldDeclaration};
    use ix_trace_rs::trace;

    fn key(name: &str) -> NodeKey {
        crate::check::test_exact::node_key_of(
            "evaluator-view",
            vec![PathSegment::Text(name.to_owned())],
            0,
        )
        .expect("the fixture key is valid")
    }

    /// FR-359-AC-2: project slots from a composite's own and inherited record
    /// declarations, while leaving unrelated declarations out of the view.
    #[trace("FR-359-AC-2")]
    #[test]
    fn evaluator_scope_projects_record_slots_only_from_composite_ancestors() {
        let base_key = key("Base");
        let child_key = key("Child");
        let unrelated_key = key("Unrelated");
        let base_field = FieldDeclaration::new("value", ValueType::Integer, Presence::Required);
        let child_field = FieldDeclaration::new("value", ValueType::Integer, Presence::Required);
        let child_prefix = FieldDeclaration::new("prefix", ValueType::Integer, Presence::Required);
        let unrelated_field =
            FieldDeclaration::new("value", ValueType::Integer, Presence::Required);
        let types = crate::check::test_exact::type_environment(
            [
                CompositeDeclaration::new(
                    base_key.clone(),
                    "Base",
                    CompositeShape::Record(vec![base_field]),
                ),
                CompositeDeclaration::new(
                    child_key.clone(),
                    "Child",
                    CompositeShape::Record(vec![child_prefix, child_field]),
                )
                .with_supertypes(vec![base_key.clone()]),
                CompositeDeclaration::new(
                    unrelated_key.clone(),
                    "Unrelated",
                    CompositeShape::Record(vec![unrelated_field]),
                ),
            ],
            [],
        );
        let scope = crate::check::test_exact::scope_over(types);

        let values = filament_exact::ValueLimits {
            integer_bits: 1 << 16,
            decimal_digits: 1 << 16,
            scale_expansion: 1 << 16,
            text_input_bytes: 1 << 16,
            text_scalars: 1 << 16,
            normalized_scalars: 1 << 16,
            unit_edges: 1 << 16,
            value_occurrences: 1 << 16,
        };
        let bounds = filament_exact::Bounds::new(values, filament_exact::Cancel::new());
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 1 << 34);
        let evaluator_scope = scope
            .scope_view(&bounds, &storage)
            .expect("the projection fits the bounds");
        let inherited = RecordField::new(base_key, "value");
        assert_eq!(evaluator_scope.record_slot(&child_key, &inherited), Some(1));
        assert_eq!(
            evaluator_scope.record_slot(&unrelated_key, &inherited),
            None
        );
    }
}

pub(crate) fn source_import_key(
    source: &fsl_foundation::source::provenance::RawSourceRef,
    qualifier: &str,
) -> String {
    format!(
        "\0{}:{}{}:{}{}",
        source.authority().len(),
        source.authority(),
        source.identity().len(),
        source.identity(),
        qualifier
    )
}

/// Every declared function signature, index-aligned with the package's
/// functions, with a by-name index built once so resolving a call
/// is a map lookup, not a scan of every signature.
#[derive(Debug, Default)]
pub(crate) struct Signatures {
    entries: Vec<Signature>,
    /// Each declared name's first positions in `entries`.
    names: BTreeMap<String, NamePositions>,
}

/// One name's first positions among the [`Signatures`] that declare it.
#[derive(Clone, Copy, Debug)]
struct NamePositions {
    /// The first signature with this name, callable by name or not.
    first: usize,
    /// The first one an ordinary named call may resolve to.
    callable: Option<usize>,
}

impl Signatures {
    /// Index `entries` by name.
    pub(crate) fn new(entries: Vec<Signature>) -> Self {
        let mut names: BTreeMap<String, NamePositions> = BTreeMap::new();
        for (index, signature) in entries.iter().enumerate() {
            let callable = signature.callable_by_name.then_some(index);
            names
                .entry(signature.name.clone())
                .and_modify(|positions| {
                    positions.callable = positions.callable.or(callable);
                })
                .or_insert(NamePositions {
                    first: index,
                    callable,
                });
        }
        Self { entries, names }
    }

    /// The first signature named `name` that an ordinary named call may
    /// resolve to, with its index.
    pub(crate) fn callable(&self, name: &str) -> Option<(usize, &Signature)> {
        let index = self.names.get(name)?.callable?;
        Some((index, self.entries.get(index)?))
    }

    /// The index of the first signature, callable by name or not, named
    /// `name`.
    pub(crate) fn position(&self, name: &str) -> Option<usize> {
        self.names.get(name).map(|positions| positions.first)
    }

    /// Whether any signature, callable by name or not, is named `name`.
    pub(crate) fn declares(&self, name: &str) -> bool {
        self.names.contains_key(name)
    }

    /// Every signature, in declaration order.
    pub(crate) fn as_slice(&self) -> &[Signature] {
        &self.entries
    }
}

impl From<Vec<Signature>> for Signatures {
    fn from(entries: Vec<Signature>) -> Self {
        Self::new(entries)
    }
}

/// The unit bounds of the model alias each parameter and the result of a
/// source function is typed by (FSpec FR-154-AC-31); empty where the type is
/// no bounded alias.
#[derive(Clone, Debug, Default)]
pub(crate) struct SignatureBounds {
    pub(crate) parameters: Vec<Vec<MemberBound>>,
    pub(crate) result: Vec<MemberBound>,
}

/// A function's declared signature.
#[derive(Debug)]
pub(crate) struct Signature {
    pub(crate) name: String,
    pub(crate) parameters: Vec<(String, ValueType)>,
    pub(crate) result: ValueType,
    /// Whether an ordinary named [`ExprNode::Call`] may resolve to this
    /// signature (TC-196 D07's bypass: a crate-internal FR-151 synthesized
    /// dispatch candidate body or precondition clause is never callable by
    /// plain name, only reachable through a real dispatched call).
    pub(crate) callable_by_name: bool,
}

impl Signature {
    /// This signature copied under `bounds` and `storage`.
    ///
    /// # Errors
    /// The kernel stop of copying a declared type.
    pub(crate) fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let mut parameters = Vec::with_capacity(self.parameters.len());
        for (name, value_type) in &self.parameters {
            parameters.push((name.clone(), value_type.checked_copy(bounds, storage)?));
        }
        Ok(Self {
            name: self.name.clone(),
            parameters,
            result: self.result.checked_copy(bounds, storage)?,
            callable_by_name: self.callable_by_name,
        })
    }
}

/// Whether a [`Local`] is an operation/function parameter (bound once, for
/// the whole declaration, never re-bound) or an ordinary bound local (a
/// `let`, or a query/count/sum/accumulate binder) -- the distinction
/// [`Typer::captured_before`] needs for FR-042-AC-3's let-alias rule: only a
/// `Bound` local, never a `Parameter`, counts as "captured" by a `let`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum LocalKind {
    Parameter,
    Bound,
}

/// A local name in scope.
struct Local {
    name: String,
    value_type: ValueType,
    slot: Slot,
    location: Location,
    kind: LocalKind,
}

/// One typing pass over a function or standalone expression.
pub(crate) struct Typer<'a> {
    scope: &'a Scope,
    authoring_spans: Option<&'a fsl_forms::ExpressionSpans>,
    authoring_source: Option<&'a RawSourceRef>,
    source_owner: Option<fsl_foundation::source::provenance::RawSourceRef>,
    domain_owner: Option<&'a DeclarationKey>,
    complete_value: bool,
    /// Protocol captures still check divisor definedness before a profile
    /// refusal, as required by FR-381's total-initializer rule.
    protocol_capture_definedness: bool,
    /// The derived StateModel family of a helper function body.
    model_family: bool,
    signatures: &'a Signatures,
    context: Option<crate::family::CheckContext<'a, Scope>>,
    limits: CheckingLimits,
    nodes: &'a mut u64,
    /// Whether the current expression is a Set/Bag fold step (FR-701).
    min_max_fold_step: bool,
    /// Let slots whose bound integer value lowers at Integer despite a
    /// bounded checked type. Slots are unique throughout this typing pass.
    integer_lowered_locals: BTreeSet<Slot>,
    /// The caller's cancellation handle, polled at every node charge
    /// (FR-276).
    cancel: Option<&'a Cancel>,
    /// The bounds and storage this pass copies and builds kernel values
    /// under; the cancellation handle is the one set by [`Self::with_cancel`].
    exec: super::stage_exec::StageExec,
    locals: Vec<Local>,
    /// The index in `locals` of the local each name is bound to. A name is
    /// bound at most once at a time ([`Self::bind`] refuses a second
    /// binding), so a name resolves in constant time at any nesting.
    local_names: HashMap<String, usize>,
    slots: usize,
    /// The name each slot was bound under, indexed by slot (FR-092: a
    /// parameter node binds its binder's name).
    slot_names: Vec<String>,
    /// The clause this declaration is (FR-151's dispatch-call restriction;
    /// also the only signal `pre(...)` needs: `pre(...)` is legal exactly in
    /// [`ClauseKind::Postcondition`] -- FR-153's own anchor table;
    /// shared-grammar.md's "self, result and pre(...) are caller-side anchor
    /// operations" -- and refused `wrong_snapshot`/`wrong-anchor` in every
    /// other clause kind, including a standalone `check_expression` call).
    clause_kind: ClauseKind,
    /// The state clause this pass types (FR-104), or `None` for a function,
    /// a measure or a standalone expression: only a state clause binds
    /// `self`, `result` and admits `reaches`.
    state: Option<StateContext>,
    /// The package's quantity units, then every compound unit this pass
    /// formed as a product or quotient type.
    units: UnitScope<'a>,
    /// The nodes typed so far, each stored once a parent names it.
    body: BodyBuilder,
    /// The concrete populations a refinement row reads (FR-139); `None`
    /// outside a refinement declaration, where a population name resolves
    /// through `named` (FR-391) and `seq` refuses
    /// `unsupported_construct`/`expression-form`.
    populations: Option<PopulationScope>,
    /// The populations a population position may name (FR-391); `None`
    /// outside one, where a `M::P` name names no population.
    named: Option<NamedScope>,
    /// The history fields a refinement row reads (FR-138); empty outside a
    /// refinement declaration, where the name of one is a missing field.
    history: &'a [ScopedHistory],
    /// What a `hyper` clause's condition reads beyond a state clause's
    /// (FR-487); `None` everywhere else.
    hyper: Option<HyperTyping>,
    /// The guarded clock places `present(r.f)` reads by the owner `r`
    /// (FR-230 "Presence is derived"); empty outside a timed predicate.
    pub(super) presence_places: Vec<super::timed_model::PresencePlace>,
    /// The targets a step identity read resolves against, only in temporal
    /// clause expressions.
    step_targets: Option<&'a super::step_read::StepReadTargets>,
    /// Whether a step identity read (FSpec FR-828) is legal here: only in a
    /// temporal clause's `holds` atom, capture initialiser and `when` guard.
    step_reads: bool,
    /// The reads of a step the unit does not hold, in the order they were met
    /// (FSpec FR-828-AC-10): the typing continues past each so a clause reports
    /// all of them.
    step_misses: std::cell::RefCell<Vec<SemanticCheckRefusal>>,
}

/// What the typer reads of a `hyper` clause's atom or `match` conjunct
/// (FR-487): an indexed read `e @ t` types as `e` and a step label as the
/// slot [`hyper_lowering::step_slot_name`] names, bound beforehand.
#[derive(Debug, Default)]
pub(crate) struct HyperTyping {
    /// Hyper roots that must not be rebound by a value-level local.
    pub(crate) reserved_roots: BTreeSet<String>,
    /// The text of each operation a label constant may name, by the
    /// qualified name the constant is written as.
    pub(crate) labels: BTreeMap<String, String>,
    /// The fields of each HP-1 execution variable, with their shared body
    /// binder slots and checked types.
    pub(crate) executions: BTreeMap<String, BTreeMap<String, (usize, ValueType)>>,
    /// The fields of each finite trace variable's state record, with their
    /// shared body binder slots and checked types.
    pub(crate) finite_traces: BTreeMap<String, BTreeMap<String, (usize, ValueType)>>,
}

/// One history field a refinement row's expression may read (FR-138).
#[derive(Debug)]
pub(crate) struct ScopedHistory {
    /// The concrete object type the refinement adds the field to.
    pub(crate) object_type: EffectiveId,
    /// The field's name.
    pub(crate) name: String,
    /// The field's declared type.
    pub(crate) value_type: ValueType,
}

/// The value of the enum member `member` of `binding`: its identity and its
/// own canonical rank (ADR-013 O-14/OQ-D), which `member.position()` is,
/// verified at `AdmittedEnumDeclaration::admit_member`
/// (`value/enumeration.rs`).
pub(crate) fn enum_value(
    binding: &EnumBinding,
    member: &EnumValue,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Value, filament_exact::Stop> {
    let rank = u32::try_from(member.position())
        .expect("an admitted enum has far fewer than u32::MAX members");
    let variant = mint_variant_id(binding.declaration.key(), member.case(), bounds, storage)?;
    Ok(Value::Enum(EnumMember::construct(
        variant, rank, bounds, storage,
    )?))
}

/// The concrete populations a refinement row's expression may name (FR-139,
/// ADR-020 RM-8).
#[derive(Clone, Debug, Default)]
pub(crate) struct PopulationScope {
    pub(crate) populations: Vec<ScopedPopulation>,
}

/// One concrete population a row may name, with the name a row spells it
/// by.
#[derive(Clone, Debug)]
pub(crate) struct ScopedPopulation {
    /// The qualified name a row writes, `Alias::name`.
    pub(crate) name: String,
    /// The population's declaration.
    pub(crate) key: DeclarationKey,
    /// The object type its members are, `T` of `Set<Reference<T>>[0, n]`.
    pub(crate) member: EffectiveId,
}

/// The domain-package populations a population position may name
/// (FR-391): the body of a unit-level state clause or a `holds` atom.
#[derive(Clone, Debug, Default)]
pub(crate) struct NamedScope {
    /// Every population of the unit's models, by the name `M::P` spells.
    pub(crate) populations: Vec<NamedPopulation>,
    /// The model aliases that also name an enum of the unit: a two-segment
    /// name under one is ambiguous.
    pub(crate) ambiguous: Vec<String>,
    /// Every model alias of the unit: a two-segment name under one that
    /// names no population is missing at its second segment.
    pub(crate) aliases: Vec<String>,
    pub(crate) plan_operations: Vec<(String, EffectiveId, String)>,
    pub(crate) plan_parameter_origins: BTreeMap<(EffectiveId, String, String), serde_json::Value>,
}

/// One population a population position may name (FR-391).
#[derive(Clone, Debug)]
pub(crate) struct NamedPopulation {
    /// The qualified name a clause writes, `Alias::P`.
    pub(crate) name: String,
    /// The population's declaration.
    pub(crate) key: DeclarationKey,
    /// Its declared member types.
    pub(crate) members: Vec<EffectiveId>,
    /// The requirement-record domain it adds (FR-104 "Requirements").
    pub(crate) domain: filament_checked::model::population::PopulationDomain,
    /// The unit's authored bound on it (FR-380).
    pub(crate) bound: Option<filament_checked::node::AuthoredBound>,
}

impl NamedScope {
    /// The scope over `models`, with `scope`'s enums for the ambiguity rule.
    #[implements("FR-480-AC-21")]
    pub(crate) fn of(
        models: &[super::lowering::AdmittedModel],
        scope: &Scope,
        unit: Option<&RawSourceRef>,
    ) -> Self {
        let mut populations = Vec::new();
        let mut ambiguous = Vec::new();
        let mut aliases = Vec::new();
        let mut plan_operations = Vec::new();
        let mut plan_parameter_origins = BTreeMap::new();
        for model in models {
            let Some(alias) = model.alias() else {
                continue;
            };
            // A source model's populations are visible in its own unit only.
            if !model.visible_in(unit) {
                continue;
            }
            // A model on another package than the unit's own binding of the
            // alias is not the unit's (FR-480-AC-21).
            if unit.is_some() && !scope.model_spellings().reads(unit, model) {
                continue;
            }
            aliases.push(alias.to_owned());
            plan_parameter_origins.extend(model.plan_parameter_origins());
            plan_operations.extend(
                model
                    .plan_operation_order()
                    .into_iter()
                    .map(|(owner, name)| (alias.to_owned(), owner, name)),
            );
            if scope.names_enum(alias) {
                ambiguous.push(alias.to_owned());
            }
            populations.extend(model.named_populations().map(|record| NamedPopulation {
                name: super::source_model::qualified(alias, record.name),
                key: record.key.clone(),
                members: record.members,
                domain: filament_checked::construct::population_domain(
                    record.canonical,
                    record.ordinal,
                    record.bound.map(|bound| bound.maximum),
                ),
                bound: record.bound.cloned(),
            }));
        }
        Self {
            populations,
            ambiguous,
            aliases,
            plan_operations,
            plan_parameter_origins,
        }
    }

    /// This scope narrowed to the populations of the model alias `alias`:
    /// a population of another alias is then missing at its second segment.
    pub(crate) fn of_alias(mut self, alias: &str) -> Self {
        self.populations
            .retain(|population| alias_of(&population.name) == Some(alias));
        self
    }

    /// This scope narrowed to the populations of the package `package`, for
    /// a caller that names no unit and knows the package of its model
    /// (FR-480-AC-22).
    pub(crate) fn of_package(mut self, package: &str) -> Self {
        self.populations
            .retain(|population| population.key.package == package);
        self
    }

    /// The population `name` spells, when it spells one.
    pub(crate) fn named(&self, name: &str) -> Option<&NamedPopulation> {
        self.populations
            .iter()
            .find(|population| population.name == name)
    }

    /// The population whose declaration is `key`.
    pub(crate) fn keyed(&self, key: &DeclarationKey) -> Option<&NamedPopulation> {
        self.populations
            .iter()
            .find(|population| &population.key == key)
    }

    /// Whether `name` is two segments whose first is a model alias that
    /// also names an enum of the unit.
    pub(crate) fn is_ambiguous(&self, name: &str) -> bool {
        alias_of(name).is_some_and(|alias| self.ambiguous.iter().any(|known| known == alias))
    }

    /// Whether `name` is two segments whose first is a model alias of the
    /// unit (FR-391 "Resolution").
    pub(crate) fn is_under_alias(&self, name: &str) -> bool {
        alias_of(name).is_some_and(|alias| self.aliases.iter().any(|known| known == alias))
    }
}

/// The first segment of `name` when it is exactly two segments.
fn alias_of(name: &str) -> Option<&str> {
    let mut segments = name.split("::");
    match (segments.next(), segments.next(), segments.next()) {
        (Some(alias), Some(_), None) => Some(alias),
        _ => None,
    }
}

/// A state clause's own typing context (FR-104 "Typing"): its kind, the
/// operation a `pre` or `post` clause names, and the slots `self` and
/// `result` are bound to.
#[derive(Debug)]
pub(crate) struct StateContext {
    pub(crate) parent_projections:
        BTreeMap<filament_semantic_value::declaration::FieldRef, (ValueType, Presence)>,
    /// The clause kind.
    pub(crate) kind: filament_semantic_value::temporal::StateClauseKind,
    /// The operation's name, for a `pre` or `post` clause.
    pub(crate) operation: Option<String>,
    /// The operation designator exactly as written in the state clause
    /// header. Qualified operation-parameter reads are valid only for this
    /// active designator (including an inherited operation on the current
    /// subtype).
    pub(crate) authored_operation: Option<String>,
    /// The slot `self` reads.
    pub(crate) self_slot: Slot,
    /// The slot `result` reads: only in a postcondition of an operation
    /// that declares a result.
    pub(crate) result_slot: Option<Slot>,
}

fn refuse(location: &Location, cause: CheckCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(cause),
    }
}

/// One poll of `cancel` at `location`: the refusal of the cancellation the
/// poll saw, if it saw one.
pub(crate) fn poll_cancel(
    cancel: Option<&Cancel>,
    location: &Location,
) -> Result<(), SemanticCheckRefusal> {
    match cancel {
        Some(cancel) if cancel.poll() => match cancel.tripped() {
            Some(cause) => Err(refuse(
                location,
                CheckCause::Stopped(filament_exact::Stop::Cancelled { cause }),
            )),
            None => Ok(()),
        },
        _ => Ok(()),
    }
}

/// Grow a declared-type walk's worklist by `additional` entries, refusing a
/// denied allocation as the storage failure it is (FR-534-AC-2).
fn reserve_pending<T>(
    pending: &mut Vec<T>,
    additional: usize,
    location: &Location,
) -> Result<(), SemanticCheckRefusal> {
    pending.try_reserve(additional).map_err(|_| {
        refuse(
            location,
            CheckCause::TypeCheckStorage(filament_exact::PhysicalStop::Allocation {
                requested_bytes: additional.saturating_mul(std::mem::size_of::<T>()),
            }),
        )
    })
}

fn mismatch(location: &Location) -> SemanticCheckRefusal {
    SemanticCheckRefusal::ill_typed(location, IllTypedCause::TypeMismatch)
}

#[implements("FR-495-AC-6", "FR-495-AC-9")]
fn operand_mismatch(
    location: &Location,
    operator: fsl_forms::BinaryOperator,
    left_type: ValueType,
    right_type: ValueType,
) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(CheckCause::OperandTypeMismatch {
            operator,
            left_type: Box::new(left_type),
            right_type: Box::new(right_type),
        }),
    }
}

fn ordering_binary_operator(operator: OrderingOperator) -> fsl_forms::BinaryOperator {
    match operator {
        OrderingOperator::Less => fsl_forms::BinaryOperator::Less,
        OrderingOperator::LessOrEqual => fsl_forms::BinaryOperator::LessOrEqual,
        OrderingOperator::Greater => fsl_forms::BinaryOperator::Greater,
        OrderingOperator::GreaterOrEqual => fsl_forms::BinaryOperator::GreaterOrEqual,
    }
}

/// Whether the steps `path` read the clock place whose steps are `steps`: a
/// union case is the field read after its union field, and a selector is a
/// slot step. Each selector's index in `path` comes back, in order.
fn named_by(
    steps: &[ClockPlaceStep],
    path: &[(Option<&str>, Option<Location>)],
) -> Option<Vec<usize>> {
    use ClockPlaceStep;
    if steps.len() != path.len() {
        return None;
    }
    let mut slots = Vec::new();
    for (index, (step, read)) in steps.iter().zip(path).enumerate() {
        match (step, read) {
            (ClockPlaceStep::Field(name) | ClockPlaceStep::Union(name), (Some(read), _))
                if name == read => {}
            (ClockPlaceStep::Slot(_), (None, Some(_))) => slots.push(index),
            // A different field name, a field read where a slot is, a selector
            // where a field is.
            (ClockPlaceStep::Field(_) | ClockPlaceStep::Union(_), (Some(_), _))
            | (ClockPlaceStep::Field(_) | ClockPlaceStep::Union(_), (None, _))
            | (ClockPlaceStep::Slot(_), (Some(_), _))
            | (ClockPlaceStep::Slot(_), (None, None)) => return None,
        }
    }
    Some(slots)
}

fn quantity_unit(value_type: &ValueType) -> Option<&filament_exact::UnitId> {
    match value_type {
        ValueType::Quantity(unit) => Some(unit),
        ValueType::BoundedQuantity(bounded) => Some(bounded.unit()),
        ValueType::CarriedQuantity(carried) => Some(carried.unit()),
        _ => None,
    }
}

fn uncarried_quantity_unit(value_type: &ValueType) -> Option<&filament_exact::UnitId> {
    match value_type {
        ValueType::Quantity(unit) => Some(unit),
        ValueType::BoundedQuantity(bounded) => Some(bounded.unit()),
        _ => None,
    }
}

/// Exact scalar operands that preserve the explicitly written quantity unit
/// under FR-142 quantity scaling.
fn is_exact_quantity_factor(value_type: &ValueType) -> bool {
    matches!(
        value_type,
        ValueType::Integer | ValueType::Int(_) | ValueType::Rational(_) | ValueType::Decimal(_)
    )
}

fn ineligible(location: &Location) -> SemanticCheckRefusal {
    SemanticCheckRefusal::ill_typed(location, IllTypedCause::OperatorIneligible)
}

fn node(kind: NodeKind<NodeId>, value_type: ValueType, location: &Location) -> NodeDraft {
    NodeDraft {
        kind,
        value_type,
        location: location.clone(),
        equality_producer: None,
        field_population: None,
        equality_range_context: None,
        type_argument: None,
        binder_annotation: None,
    }
}

fn is_integer(value_type: &ValueType) -> bool {
    matches!(value_type, ValueType::Integer | ValueType::Int(_))
}

/// A comparison of a guarded clock place with `absent`, read as the place's
/// presence (FR-230 "Presence and element members").
pub(super) struct AbsentComparison<'e> {
    /// The place's owner `r` of `r.f` or `r.f.c`.
    pub(super) owner: ExprRef<'e>,
    /// The owner's location.
    pub(super) owner_location: Location,
    /// The place's field.
    pub(super) field: String,
    /// The union case of the place, when it is one.
    pub(super) case: Option<String>,
    /// Whether the comparison requires the place present (`!=`).
    pub(super) present: bool,
}

/// Whether `expression`'s own syntax contains a form `pre(...)`'s anchor can
/// act on: `allInstances`/`lookup` (the only reads FR-153 anchors), or a
/// nested `pre(...)` (idempotent by construction: a nested `pre` with no
/// eligible read of its own is refused independently when *it* is checked).
///
/// `Call` is deliberately *not* one of these forms, even though a call's own
/// body is legitimately anchor-sensitive: `Expression::Call` itself is never
/// eligible, but `Expression::children()` still walks into its own
/// `arguments`, so `pre(F(allInstances(p)))` stays eligible (the eligible
/// read lives in the argument, exactly as FR-042-AC-1's own example,
/// `pre(P(self.version, delta))`, needs), while `pre(F(p))` -- bare-name
/// arguments only -- is not: `F`'s callee body is a separate declaration
/// this checker cannot see into (`children()` never exposes it), so treating
/// the call itself as eligible would accept a `pre(...)` whose own visible
/// syntax is nothing but a bare parameter, silently returning `F`'s *post*
/// value (its own body runs at `Anchor::Post`, `evaluate.rs`'s
/// `NodeKind::Call` reset) under a `pre` label.
///
/// This is a syntactic, pre-typing check on purpose: `let v = allInstances(p)
/// in pre(v)` and `let q = pre(p) in allInstances(q)` (FR-042-AC-3's capture-
/// drift shapes) both fail it, because `pre(...)`'s own operand in each case
/// is nothing but a bare `Name` -- the eligible read that produced `v`, or
/// the population `pre(p)` never actually reads, sits in a sibling/ancestor
/// `Let`, not in this `pre(...)`'s own subtree. `pre(1)` and `pre(delta)`
/// (a bare parameter) fail it for the same reason: a literal or a `Name`
/// alone is never itself an eligible read.
///
/// The walk keeps its pending sub-expressions on a heap stack: it runs
/// before the typer has entered `expression`'s own levels, and its stack
/// grows by one entry per node it names, which the typer then charges.
fn contains_pre_eligible_read(expression: ExprRef<'_>) -> bool {
    let mut pending = vec![expression];
    while let Some(expression) = pending.pop() {
        if matches!(
            expression.node(),
            ExprNode::AllInstances { .. } | ExprNode::Lookup { .. } | ExprNode::Pre(_)
        ) {
            return true;
        }
        pending.extend(expression.children());
    }
    false
}

/// The name a reference expression reads through, looking past `deref`,
/// `value` and field projections: `target` for `deref(value(target.f))`,
/// `None` when the reference is not rooted at a name.
fn reference_root(expression: ExprRef<'_>) -> Option<&str> {
    let mut expression = expression;
    loop {
        match expression.node() {
            ExprNode::Name(name) => return Some(name.name.as_str()),
            ExprNode::Deref(operand)
            | ExprNode::Value(operand)
            | ExprNode::Field { operand, .. } => {
                expression = expression.at(*operand);
            }
            _ => return None,
        }
    }
}

/// One `let` a captured-alias walk has passed: its name, whether
/// its value resolves to a captured alias, and the binding it was made
/// under, as an index into the walk's binding arena. A chain of `outer`
/// links from one binding is the `let` scope, innermost first.
struct AliasBinding<'e> {
    name: &'e str,
    alias: bool,
    outer: Option<usize>,
}

/// One pending step of [`Typer::resolves_to_captured_alias`]'s walk.
enum AliasStep<'e> {
    /// Resolve an operand under the scope ending at the binding index.
    Operand(ExprRef<'e>, Option<usize>),
    /// The value of `let name = value in body` is resolved on top of the
    /// result stack: bind it, then resolve `body`.
    Bind(&'e str, ExprRef<'e>, Option<usize>),
    /// One branch of an `if` is resolved on top of the result stack: keep a
    /// `true`, otherwise resolve the other branch.
    OrElse(ExprRef<'e>, Option<usize>),
}

/// Whether a call's callee names the `Text` constructor.
#[ix_trace_rs::string_edge]
fn is_text_constructor(callee: &str) -> bool {
    callee == "Text"
}

/// Whether an expression takes its type from its context.
#[implements("FSpec-FR-143-AC-21")]
fn contextual(mut expression: ExprRef<'_>) -> bool {
    // `Some(e)` takes its payload's type from context exactly when `e` does
    // (FSpec FR-143-AC-21: `Some(3) = y` against an `Option<Int[0, 9]>`).
    while let ExprNode::Call { name, arguments } = expression.node() {
        match arguments.as_slice() {
            [argument] if is_option_some_constructor(&name.name) => {
                expression = expression.at(*argument);
            }
            _ => break,
        }
    }
    match expression.node() {
        ExprNode::Integer(_)
        | ExprNode::Float32(_)
        | ExprNode::Float64(_)
        | ExprNode::Rational(..)
        | ExprNode::DecimalValue { .. }
        | ExprNode::Collection { .. }
        | ExprNode::Map { .. }
        | ExprNode::Absent => true,
        ExprNode::Call { name, .. } if is_text_constructor(&name.name) => true,
        ExprNode::Negate(operand) => matches!(
            expression.at(*operand).node(),
            ExprNode::Integer(_) | ExprNode::DecimalValue { .. }
        ),
        ExprNode::Binary {
            operator: BinaryOperator::Divide,
            ..
        } => true,
        // A conditional whose two branches take their type from context does too:
        // `(if c then 0.10 else 0.40) * x` types the branches from `x`.
        ExprNode::If {
            then, otherwise, ..
        } => contextual(expression.at(*then)) && contextual(expression.at(*otherwise)),
        _ => false,
    }
}

impl Typer<'_> {
    /// Admit `node` where `required` is expected: identical types, a record
    /// into a record type it conforms to (FR-359), an integer into `Integer` or
    /// a containing `Int[..]`, or an integer into another `Int[..]` through a
    /// range-obligated [`NodeKind::Coerce`].
    pub(crate) fn coerce(
        &mut self,
        node: NodeDraft,
        required: &ValueType,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        if &node.value_type == required {
            if let (NodeKind::IntegerDivision { .. } | NodeKind::Local(_), ValueType::Int(target)) =
                (&node.kind, required)
            {
                if self.lowers_as_integer(&node) {
                    return self.coerced(node, target, required);
                }
            }
            return Ok(node);
        }
        match (&node.value_type, required) {
            // FR-359 items 1 and 6: a record whose most-specific type
            // conforms to the slot's record type is admitted as it is, with
            // no conversion node; its own type stays on the node. A type
            // constructor over a record is not covariant, so only the slot's
            // own record type reaches this arm.
            (ValueType::Composite(sub), ValueType::Composite(sup)) => {
                let conforms = self
                    .scope
                    .types
                    .composite_conforms(sub, sup, self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(&node.location, &stop))?;
                if conforms {
                    Ok(node)
                } else {
                    Err(mismatch(&node.location))
                }
            }
            (ValueType::Integer | ValueType::Int(_), ValueType::Integer) => Ok(node),
            (ValueType::Int(source), ValueType::Int(target))
                if matches!(
                    node.kind,
                    NodeKind::IntegerDivision { .. } | NodeKind::Local(_)
                ) && target.lower() <= source.lower()
                    && source.upper() <= target.upper()
                    && self.lowers_as_integer(&node) =>
            {
                self.coerced(node, target, required)
            }
            (ValueType::Int(source), ValueType::Int(target))
                if target.lower() <= source.lower() && source.upper() <= target.upper() =>
            {
                Ok(node)
            }
            (ValueType::Integer | ValueType::Int(_), ValueType::Int(target)) => {
                self.coerced(node, target, required)
            }
            _ => Err(mismatch(&node.location)),
        }
    }

    /// `node` under a range-obligated [`NodeKind::Coerce`] into `target`,
    /// typed `required`, both copied from the caller's type.
    fn coerced(
        &mut self,
        node: NodeDraft,
        target: &filament_exact::IntegerInterval,
        required: &ValueType,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let location = node.location.clone();
        let target = target
            .checked_copy(self.bounds(), self.storage())
            .map_err(|stop| self.stopped(&location, &stop))?;
        let value_type = self.copy_type(required, &location)?;
        Ok(NodeDraft {
            kind: NodeKind::Coerce(self.push(node), target),
            value_type,
            location,
            equality_producer: None,
            field_population: None,
            equality_range_context: None,
            type_argument: None,
            binder_annotation: None,
        })
    }
}

fn bound(
    minimum: u64,
    maximum: u64,
    location: &Location,
) -> Result<CardinalityBound, SemanticCheckRefusal> {
    CardinalityBound::new(minimum, maximum)
        .map_err(|_| refuse(location, CheckCause::UnrepresentableBound))
}

impl<'a> Typer<'a> {
    pub(crate) fn new(
        scope: &'a Scope,
        signatures: &'a Signatures,
        limits: CheckingLimits,
        nodes: &'a mut u64,
        clause_kind: ClauseKind,
    ) -> Self {
        Self {
            scope,
            authoring_spans: None,
            authoring_source: None,
            source_owner: None,
            domain_owner: None,
            complete_value: scope.complete_value,
            protocol_capture_definedness: false,
            model_family: false,
            signatures,
            context: None,
            limits,
            nodes,
            min_max_fold_step: false,
            integer_lowered_locals: BTreeSet::new(),
            cancel: None,
            exec: super::stage_exec::StageExec::checking(&limits, Cancel::new()),
            locals: Vec::new(),
            local_names: HashMap::new(),
            slots: 0,
            slot_names: Vec::new(),
            clause_kind,
            state: None,
            units: UnitScope::new(scope.types.units()),
            body: BodyBuilder::default(),
            populations: None,
            named: None,
            history: &[],
            hyper: None,
            presence_places: Vec::new(),
            step_targets: None,
            step_reads: false,
            step_misses: std::cell::RefCell::new(Vec::new()),
        }
    }

    #[must_use]
    pub(crate) fn with_source_owner(
        mut self,
        source: Option<fsl_foundation::source::provenance::RawSourceRef>,
    ) -> Self {
        // A nested model check reads type names through the same unit.
        self.context = self
            .context
            .take()
            .map(|cx| cx.with_source_owner(source.clone()));
        self.source_owner = source;
        self
    }

    #[must_use]
    pub(crate) fn with_domain_owner(mut self, owner: Option<&'a DeclarationKey>) -> Self {
        self.domain_owner = owner;
        self
    }

    /// The package scope as this pass's source unit reads its type names.
    pub(crate) fn source_scope(&self) -> SourceScope<'_> {
        SourceScope {
            domain_owner: self.domain_owner,
            ..self.scope.in_source(
                self.source_owner.as_ref(),
                super::exact_ops::Exact::new(self.exec.bounds(), self.exec.storage()),
            )
        }
    }

    /// Admit a qualified expression target through its domain owner's namespace.
    #[implements("FR-103-AC-15", "FR-366-AC-13", "FSpec-FR-470-AC-3")]
    pub(crate) fn check_domain_qualifier(
        &self,
        name: &str,
        location: &Location,
    ) -> Result<(), SemanticCheckRefusal> {
        if let Some(qualifier) = self.invalid_domain_qualifier(name) {
            return Err(refuse(
                location,
                self.unaliased_domain_case(name, qualifier)
                    .unwrap_or_else(|| CheckCause::MissingName(qualifier.to_owned())),
            ));
        }
        Ok(())
    }

    /// The cause of `name` when it reaches for a case of a variant type of
    /// the owner's package without the owner's self alias.
    #[ix_trace_rs::string_edge]
    fn unaliased_domain_case(&self, name: &str, qualifier: &str) -> Option<CheckCause> {
        let owner = self.domain_owner?;
        let (path, case) = name.rsplit_once("::")?;
        let variant = path.rsplit("::").next()?;
        let spellings = &self.scope.model_spellings;
        spellings
            .declares_variant(owner, variant)
            .then(|| CheckCause::UnaliasedDomainCase {
                qualifier: qualifier.to_owned(),
                variant: variant.to_owned(),
                case: case.to_owned(),
                namespace: spellings.self_alias(owner).map(str::to_owned),
            })
    }

    fn invalid_domain_qualifier<'n>(&self, name: &'n str) -> Option<&'n str> {
        let owner = self.domain_owner?;
        let (qualifier, _) = name.split_once("::")?;
        (!self
            .scope
            .model_spellings
            .names_owner_namespace(owner, qualifier))
        .then_some(qualifier)
    }

    /// The first token of an unauthorized qualifier with its authored span.
    #[implements("FR-355-AC-11", "FR-366-AC-13")]
    fn missing_domain_qualifier(&self, name: &fsl_forms::NameForm) -> Option<fsl_forms::NameForm> {
        let qualifier = self.invalid_domain_qualifier(&name.name)?;
        let start = name.span.start;
        let end = start.saturating_add(qualifier.len()).min(name.span.end);
        Some(fsl_forms::NameForm::new(
            qualifier,
            fsl_foundation::Span { start, end },
        ))
    }

    pub(crate) fn is_domain_clause(&self) -> bool {
        self.domain_owner.is_some()
    }

    pub(crate) fn imported(&self, qualifier: &str) -> Option<&'a super::AdmittedImport> {
        if self.is_domain_clause() {
            return None;
        }
        let scope: &'a Scope = self.scope;
        scope.imported_for_source(self.source_owner.as_ref(), qualifier)
    }

    /// The static range of the integer `node` computes (FR-139), its
    /// arithmetic's stop refused at `location`.
    pub(crate) fn static_range(
        &self,
        node: &NodeDraft,
        location: &Location,
    ) -> Result<Option<super::ir::IntegerRange>, SemanticCheckRefusal> {
        super::ir::static_integer_range(
            (&node.kind, &node.value_type),
            &|id| {
                self.body
                    .get(id)
                    .map(|found| (&found.kind, &found.value_type))
            },
            super::exact_ops::Exact::new(self.bounds(), self.storage()),
        )
        .map_err(|stop| self.stopped(location, &stop))
    }

    /// Whether an integer argument already has the catalog's Integer type
    /// when lowered, so its call needs no synthetic widening conversion.
    fn lowers_as_integer(&self, root: &NodeDraft) -> bool {
        let mut pending = vec![root];
        while let Some(node) = pending.pop() {
            match &node.value_type {
                ValueType::Integer => return true,
                ValueType::Int(_) => {}
                _ => continue,
            }
            let children = match &node.kind {
                NodeKind::IntegerDivision { .. } => return true,
                NodeKind::Local(slot) if self.integer_lowered_locals.contains(slot) => return true,
                NodeKind::If {
                    then, otherwise, ..
                } => vec![*then, *otherwise],
                NodeKind::Let { body, .. } => vec![*body],
                NodeKind::Case { arms, .. } => arms.iter().map(|arm| arm.body).collect(),
                _ => Vec::new(),
            };
            pending.extend(children.into_iter().filter_map(|id| self.body.get(id)));
        }
        false
    }

    /// Whether an unconverted integer equality operand lowers at the builtin
    /// `Integer` node by the rule `lowers_as_integer` states (the typer form of
    /// `lowered_integer_types`): FR-495-AC-24 compares such an operand as that
    /// node, never as its checked interval.
    fn equality_operand_lowers_as_integer(&self, operand: &TypedOperand) -> bool {
        !operand.converts()
            && matches!(
                operand.node.value_type,
                ValueType::Int(_) | ValueType::Integer
            )
            && self.lowers_as_integer(&operand.node)
    }

    /// This pass reading the concrete populations `populations` as a
    /// refinement row does (FR-139).
    #[must_use]
    pub(crate) fn with_populations(mut self, populations: PopulationScope) -> Self {
        self.populations = Some(populations);
        self
    }

    /// This pass typing a temporal clause's own expression, where a step
    /// identity read is legal (FSpec FR-828 "Where a read is legal").
    #[must_use]
    pub(crate) fn with_step_reads(
        mut self,
        targets: &'a super::step_read::StepReadTargets,
    ) -> Self {
        self.step_targets = Some(targets);
        self.step_reads = true;
        self
    }

    /// The refusals of the reads of a missing step met so far, taken.
    pub(crate) fn take_step_misses(&self) -> Vec<SemanticCheckRefusal> {
        std::mem::take(&mut *self.step_misses.borrow_mut())
    }

    /// This pass typing a population position (FR-391): `M::P` names a
    /// population of `named`.
    #[must_use]
    pub(crate) fn with_named_populations(mut self, named: NamedScope) -> Self {
        self.named = Some(named);
        self
    }

    /// This pass typing a timed predicate, whose `present(r.f)` may read
    /// the guarded clock places `places` (FR-230 "Presence is derived").
    #[must_use]
    pub(crate) fn with_presence_places(
        mut self,
        places: Vec<super::timed_model::PresencePlace>,
    ) -> Self {
        self.presence_places = places;
        self
    }

    fn clock_presence_places(&self) -> &[super::timed_model::PresencePlace] {
        if self.presence_places.is_empty() {
            &self.scope.clock_presence_places
        } else {
            &self.presence_places
        }
    }

    /// This pass typing the atom or `match` conjunct of a `hyper` clause
    /// (FR-487).
    #[must_use]
    pub(crate) fn with_hyper(mut self, hyper: HyperTyping) -> Self {
        self.hyper = Some(hyper);
        self
    }

    /// This pass reading the history fields `history` as a refinement row
    /// does (FR-138).
    #[must_use]
    pub(crate) fn with_history(mut self, history: &'a [ScopedHistory]) -> Self {
        self.history = history;
        self
    }

    /// This pass polling `cancel` at every node charge (FR-276). A cancelled
    /// handle refuses the next node with the cancellation the poll saw.
    #[must_use]
    pub(crate) fn with_cancel(mut self, cancel: Option<&'a Cancel>) -> Self {
        self.cancel = cancel;
        if let Some(cancel) = cancel {
            self.exec = super::stage_exec::StageExec::checking(&self.limits, cancel.clone());
        }
        self
    }

    /// `value_type` copied under this pass's bounds and storage, a stop
    /// refused at `location`.
    pub(crate) fn copy_type(
        &self,
        value_type: &ValueType,
        location: &Location,
    ) -> Result<ValueType, SemanticCheckRefusal> {
        value_type
            .checked_copy(self.exec.bounds(), self.exec.storage())
            .map_err(|stop| super::stage_exec::stop_refusal(location, &stop))
    }

    /// `draft` copied under this pass's bounds and storage, a stop refused at
    /// `location`.
    pub(crate) fn copy_draft(
        &self,
        draft: &NodeDraft,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        draft
            .checked_copy(super::exact_ops::Exact::new(self.bounds(), self.storage()))
            .map_err(|stop| super::stage_exec::stop_refusal(location, &stop))
    }

    /// The value limits and cancellation this pass's kernel operations run under.
    pub(crate) const fn bounds(&self) -> &filament_exact::Bounds {
        self.exec.bounds()
    }

    /// The live byte owner of the values this pass builds and retains.
    pub(crate) const fn storage(&self) -> &filament_exact::StorageBudget {
        self.exec.storage()
    }

    /// The refusal of a kernel operation this pass ran and the kernel
    /// stopped, at `location`.
    pub(crate) fn stopped(
        &self,
        location: &Location,
        stop: &filament_exact::Stop,
    ) -> SemanticCheckRefusal {
        super::stage_exec::stop_refusal(location, stop)
    }

    /// The value of a kernel operation this pass ran, or its stop refused
    /// at `location`.
    pub(crate) fn completed<T>(
        &self,
        outcome: filament_exact::Outcome<T>,
        location: &Location,
    ) -> Result<T, SemanticCheckRefusal> {
        match outcome {
            filament_exact::Outcome::Completed(value) => Ok(value),
            filament_exact::Outcome::Stopped(stop) => Err(self.stopped(location, &stop)),
        }
    }

    pub(crate) fn with_complete_value(mut self, complete_value: bool) -> Self {
        self.complete_value = complete_value;
        self
    }

    pub(crate) fn with_protocol_capture_definedness(mut self) -> Self {
        self.protocol_capture_definedness = true;
        self
    }

    /// Type this body as a derived StateModel helper family.
    #[must_use]
    pub(crate) fn with_model_family(mut self, derived: bool) -> Self {
        self.model_family = derived;
        self
    }

    /// Appends a resolved predicate call to the enclosing check's stage
    /// state. A standalone pass without a stage context has no package to
    /// report to and records nothing.
    pub(crate) fn record_dependency_reference(
        &mut self,
        reference: super::PendingDependencyReference,
    ) {
        if let Some(cx) = self.context.as_mut() {
            cx.diagnostics.record_dependency_reference(reference);
        }
    }

    /// Borrow the enclosing family's stage state for nested model checks.
    /// The context's source unit, when it names one, is the unit this pass
    /// checks; otherwise the context takes this pass's unit, so a nested
    /// model check (`allInstances<T>`, `lookup<T>`) reads `T` through the
    /// unit that writes it (FR-480).
    pub(crate) fn with_context(mut self, cx: crate::family::CheckContext<'a, Scope>) -> Self {
        let cx = match cx.source_owner() {
            Some(owner) => {
                self.source_owner = Some(owner.clone());
                cx
            }
            None => cx.with_source_owner(self.source_owner.clone()),
        };
        self.context = Some(cx);
        self
    }

    fn model_check(
        &mut self,
        form: super::state_model::Form,
        location: &Location,
    ) -> Result<super::state_model::Checked, SemanticCheckRefusal> {
        use crate::family::FamilyContract;
        use fsl_foundation::diagnostic::StageFailure;
        let cx = self
            .context
            .as_mut()
            .ok_or_else(|| super::state_model::fault(location))?;
        super::state_model::StateModelFamily::check(
            &super::state_model::Request {
                form,
                location: location.clone(),
            },
            cx,
        )
        .map(|staged| staged.into_value())
        .map_err(|failure| match failure {
            StageFailure::Refused(refusal) => refusal,
            StageFailure::RefusedWithPayload(refusal, _) => *refusal,
            StageFailure::Limit(limit) => SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(super::limit_cause(&limit)),
            },
            StageFailure::LimitWithPayload(limit, _) => SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(super::limit_cause(&limit)),
            },
            StageFailure::Fault(fault) => SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    super::refusal::KeyFault::StageFault(fault),
                ))),
            },
            StageFailure::Cancelled(_) => super::state_model::fault(location),
            StageFailure::Stopped(stop) => SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::Stopped(stop)),
            },
        })
    }

    fn model_node(
        &mut self,
        form: super::state_model::Form,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        match self.model_check(form, location)? {
            super::state_model::Checked::Node(node) => Ok(*node),
            _ => Err(super::state_model::fault(location)),
        }
    }

    fn model_type(
        &mut self,
        form: super::state_model::Form,
        location: &Location,
    ) -> Result<ValueType, SemanticCheckRefusal> {
        match self.model_check(form, location)? {
            super::state_model::Checked::Type(value_type) => Ok(value_type),
            _ => Err(super::state_model::fault(location)),
        }
    }

    /// Store `node` as an operand of the node being built, and name it.
    fn push(&mut self, node: NodeDraft) -> NodeId {
        self.body.push(node)
    }

    /// Type this pass as the state clause `state` (FR-104): `self`, `result`
    /// and `reaches` resolve against it. Its slots are already bound.
    pub(crate) fn enter_state_clause(&mut self, state: StateContext) {
        self.state = Some(state);
    }

    /// Whether this pass types a state clause.
    pub(crate) fn in_state_clause(&self) -> bool {
        self.state.is_some()
    }

    /// The number of slots allocated so far.
    pub(crate) fn slots(&self) -> usize {
        self.slots
    }

    /// The name each slot was bound under, indexed by slot.
    pub(crate) fn slot_names(&self) -> &[String] {
        &self.slot_names
    }

    /// The declared name of `slot` (FR-400 "Canonical read projections"). A slot
    /// bound without a recorded name is an internal fault, never an empty name.
    pub(crate) fn slot_name(
        &self,
        slot: Slot,
        location: &Location,
    ) -> Result<String, SemanticCheckRefusal> {
        self.slot_names.get(slot).cloned().ok_or_else(|| {
            refuse(
                location,
                CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "S3",
                        "checked-binding-slot-has-a-declared-name",
                    ),
                ))),
            )
        })
    }

    /// Seed this typing pass with the checked graph's retained compound
    /// units so an externally supplied frame can name one as a value type.
    pub(crate) fn include_formed_units(
        &mut self,
        formed: &filament_checked::model::function::FormedUnits,
        location: &Location,
    ) -> Result<(), SemanticCheckRefusal> {
        let units = std::mem::replace(&mut self.units, UnitScope::new(self.scope.types.units()));
        let seeded = units.seed(formed.units(), self.exec.bounds(), self.exec.storage());
        self.units = seeded.map_err(|stop| self.stopped(location, &stop))?;
        Ok(())
    }

    /// Every compound unit this pass formed (FR-094: kept until lowering
    /// keys each one's type node).
    pub(crate) fn into_formed_units(self) -> filament_semantic_value::quantity::UnitTable {
        self.units.into_formed()
    }

    /// The units this pass formed, identified under its own bounds.
    ///
    /// # Errors
    ///
    /// As [`super::formed_units::identify_formed_units`].
    pub(crate) fn identify_formed_units(
        self,
    ) -> Result<
        Result<
            filament_checked::model::function::FormedUnits,
            filament_semantic_value::semantic_node::IdentityRefusal,
        >,
        filament_exact::Stop,
    > {
        let Self { units, exec, .. } = self;
        super::formed_units::identify_formed_units(
            &units.into_formed(),
            super::exact_ops::Exact::new(exec.bounds(), exec.storage()),
        )
    }

    /// The package-level declarations this typing pass resolves names
    /// against. `check::family::Application` (the relocated
    /// function-application checker) reads this to resolve a call's callee
    /// against `model_operations` and tuple-constructor types, the same way
    /// this `Typer`'s own other methods already do.
    pub(crate) fn scope(&self) -> &'a Scope {
        self.scope
    }

    /// Every function signature this typing pass may resolve an ordinary
    /// named [`ExprNode::Call`] against. `check::family::
    /// Application` reads this for name resolution and arity
    /// checking, exactly as this `Typer`'s own (now deleted) `call` method
    /// did.
    pub(crate) fn signatures(&self) -> &'a Signatures {
        self.signatures
    }

    /// Bind a parameter or local name, refusing a name in FR-488's reserved
    /// slot form or already in scope.
    pub(crate) fn bind(
        &mut self,
        name: &str,
        value_type: ValueType,
        location: &Location,
        kind: LocalKind,
    ) -> Result<Slot, SemanticCheckRefusal> {
        self.bind_declared(name, value_type, location, kind, None)
    }

    /// [`Self::bind`] for a binder whose name token is the `ordinal`th binder
    /// of the expression node at `site`, so a reserved name is refused at the
    /// identifier itself.
    pub(crate) fn bind_declared(
        &mut self,
        name: &str,
        value_type: ValueType,
        location: &Location,
        kind: LocalKind,
        site: Option<(&Location, usize)>,
    ) -> Result<Slot, SemanticCheckRefusal> {
        if let Some(mut refusal) = reserved_slot_refusal(name, None, location) {
            if let CheckCause::ReservedSlotName(cause) = refusal.cause.as_mut() {
                cause.binder = site.map(|(node, ordinal)| (node.clone(), ordinal));
            }
            return Err(refusal);
        }
        if kind == LocalKind::Bound
            && self
                .hyper
                .as_ref()
                .is_some_and(|hyper| hyper.reserved_roots.contains(name))
        {
            return Err(refuse(
                location,
                CheckCause::AmbiguousName {
                    name: name.to_owned(),
                    loci: vec![location.clone()],
                },
            ));
        }
        // FR-016: a `let` or expression binder may shadow a parameter; a name
        // that an active binder holds, or a second parameter, refuses.
        if let Some(existing) = self.local(name) {
            if !(kind == LocalKind::Bound && existing.kind == LocalKind::Parameter) {
                return Err(refuse(
                    location,
                    CheckCause::AmbiguousName {
                        name: name.to_owned(),
                        loci: vec![existing.location.clone(), location.clone()],
                    },
                ));
            }
        }
        let slot = self.slots;
        self.slots = self.slots.saturating_add(1);
        self.slot_names.push(name.to_owned());
        self.local_names.insert(name.to_owned(), self.locals.len());
        self.locals.push(Local {
            name: name.to_owned(),
            value_type,
            slot,
            location: location.clone(),
            kind,
        });
        self.observe_binder(location, slot, site);
        Ok(slot)
    }

    fn unbind(&mut self, count: usize) {
        let keep = self.locals.len().saturating_sub(count);
        let removed: Vec<String> = self.locals.drain(keep..).map(|local| local.name).collect();
        for name in removed {
            if let Some(previous) = self.locals.iter().rposition(|bound| bound.name == name) {
                self.local_names.insert(name, previous);
            } else {
                self.local_names.remove(&name);
            }
        }
    }

    /// The local bound to `name`, if any.
    fn local(&self, name: &str) -> Option<&Local> {
        self.locals.get(*self.local_names.get(name)?)
    }

    /// Whether `name` resolves (innermost binding first, matching ordinary
    /// shadowing) to a [`LocalKind::Bound`] local -- never a
    /// [`LocalKind::Parameter`] -- whose own slot was allocated before
    /// `boundary`. `boundary` is `self.slots` at the point this `pre(...)`'s
    /// own operand began checking, so a slot below it was bound outside that
    /// operand: a `let`, or a query/count/sum/accumulate binder, introduced
    /// before this `pre(...)` was ever reached. A parameter never counts,
    /// even though it is also always bound before `boundary`: it is bound
    /// once, for the whole declaration, and FR-042-AC-3's own analogue
    /// (`let s = self in pre(s.version)`) is specifically about a `let`
    /// re-binding a state root, never about the root parameter itself
    /// (`pre(self.version)`/`pre(allInstances(p))` stay legal).
    fn captured_before(&self, name: &str, boundary: usize) -> bool {
        self.local(name)
            .is_some_and(|local| local.kind == LocalKind::Bound && local.slot < boundary)
    }

    /// FR-042-AC-3's `let s = self in pre(s.version)` analogue, generalized
    /// to `allInstances`/`lookup`: whether `expression`'s own syntax reads
    /// one of them over a population operand that [`Self::resolves_to_captured_alias`]
    /// resolves to a `let`-bound alias of a state root, captured *outside*
    /// this `pre(...)`'s own operand, re-anchored only because the read
    /// syntax happens to sit inside it.
    ///
    /// The walk tracks every name a `let` *within this same walk* (i.e.
    /// within this `pre(...)`'s own operand) has since rebound, most recent
    /// last, paired with whether *that* binding's own value is itself a
    /// captured alias. A rebinding to a fresh, non-alias value (say,
    /// `allInstances(other)`) is `false` -- this operand's own `let`
    /// introducing it for itself, never "outside" it, so it does not falsely
    /// trip this check inside its own body. A rebinding that is itself a
    /// captured alias, however it is spelled -- a bare reference
    /// (`let r = q in ...`), an `if` with an aliasing arm (`let r = if c
    /// then q else q in ...`), or a further nested `let` resolving to one
    /// (`let r = (let s = q in s) in ...`) -- is `true`: aliasing an alias
    /// is still aliasing, transitively, through any of the shapes FR-153
    /// lets a population-typed expression take between `let`s, however many
    /// sit in between (PR #168 review round 4, finding 1). Neither FR-042
    /// nor FR-153's own spec text states a "bare identifier only"
    /// restriction for this specific alias-capture rule -- `bind_parameters`'s
    /// own FR-153 "direct operand" doc governs the unrelated `Population`
    /// *value-type* placement, not this syntactic alias check -- so this
    /// resolves the general case rather than special-casing one syntax.
    ///
    /// The walk and [`Self::resolves_to_captured_alias`] keep their pending
    /// sub-expressions and `let` bindings on the heap: they run before the
    /// typer has entered the operand's own levels, and each stack grows by
    /// one entry per node or `let` they name, which the typer then charges.
    fn contains_captured_pre_alias(&self, expression: ExprRef<'_>, boundary: usize) -> bool {
        let mut bindings: Vec<AliasBinding<'_>> = Vec::new();
        let mut pending: Vec<(ExprRef<'_>, Option<usize>)> = vec![(expression, None)];
        while let Some((expression, scope)) = pending.pop() {
            match expression.node() {
                ExprNode::AllInstances { population, .. } | ExprNode::Lookup { population, .. } => {
                    let population = expression.at(*population);
                    if self.resolves_to_captured_alias(population, boundary, &mut bindings, scope) {
                        return true;
                    }
                }
                ExprNode::Let {
                    name, value, body, ..
                } => {
                    let (value, body) = (expression.at(*value), expression.at(*body));
                    let alias =
                        self.resolves_to_captured_alias(value, boundary, &mut bindings, scope);
                    bindings.push(AliasBinding {
                        name,
                        alias,
                        outer: scope,
                    });
                    pending.push((body, Some(bindings.len() - 1)));
                    pending.push((value, scope));
                    continue;
                }
                _ => {}
            }
            pending.extend(
                expression
                    .children()
                    .into_iter()
                    .map(|child| (child, scope)),
            );
        }
        false
    }

    /// Whether `operand` -- a population-typed sub-expression this walk is
    /// considering as `allInstances`/`lookup`'s direct operand, or as a
    /// `let`'s own value -- resolves to a captured alias of a state root
    /// bound outside this `pre(...)`'s operand, however many `let`s or `if`
    /// branches it is spelled through. `scope` is the innermost binding in
    /// `bindings` the operand sits under; the bindings its own `let`s make
    /// are appended to `bindings`.
    ///
    /// - [`ExprNode::Name`] resolves against the scope first (innermost
    ///   within this walk wins, matching ordinary shadowing), falling back
    ///   to [`Self::captured_before`] for a name this walk never rebound.
    /// - [`ExprNode::Let`] resolves its own value first (the value may
    ///   itself be a further `let`/`if`), binds that result as `name`, and
    ///   resolves through its body under that extended scope.
    /// - [`ExprNode::If`] resolves `true` when *either* branch does: a
    ///   checker refusing statically cannot rule out the branch that
    ///   escapes, so both must be clear.
    /// - Every other shape is not itself alias-bearing syntax and resolves
    ///   `false`.
    fn resolves_to_captured_alias<'e>(
        &self,
        operand: ExprRef<'e>,
        boundary: usize,
        bindings: &mut Vec<AliasBinding<'e>>,
        scope: Option<usize>,
    ) -> bool {
        let mut resolved: Vec<bool> = Vec::new();
        let mut pending = vec![AliasStep::Operand(operand, scope)];
        while let Some(step) = pending.pop() {
            match step {
                AliasStep::Operand(operand, scope) => match operand.node() {
                    ExprNode::Name(name) => {
                        let mut at = scope;
                        let mut alias = None;
                        while let Some(binding) = at.and_then(|index| bindings.get(index)) {
                            if binding.name == name.name {
                                alias = Some(binding.alias);
                                break;
                            }
                            at = binding.outer;
                        }
                        resolved.push(
                            alias.unwrap_or_else(|| self.captured_before(&name.name, boundary)),
                        );
                    }
                    ExprNode::Let {
                        name, value, body, ..
                    } => {
                        pending.push(AliasStep::Bind(name, operand.at(*body), scope));
                        pending.push(AliasStep::Operand(operand.at(*value), scope));
                    }
                    ExprNode::If {
                        then, otherwise, ..
                    } => {
                        pending.push(AliasStep::OrElse(operand.at(*otherwise), scope));
                        pending.push(AliasStep::Operand(operand.at(*then), scope));
                    }
                    _ => resolved.push(false),
                },
                AliasStep::Bind(name, body, scope) => {
                    let alias = resolved.pop() == Some(true);
                    bindings.push(AliasBinding {
                        name,
                        alias,
                        outer: scope,
                    });
                    pending.push(AliasStep::Operand(body, Some(bindings.len() - 1)));
                }
                AliasStep::OrElse(otherwise, scope) => {
                    if resolved.last() == Some(&false) {
                        resolved.pop();
                        pending.push(AliasStep::Operand(otherwise, scope));
                    }
                }
            }
        }
        resolved.pop() == Some(true)
    }

    fn enter(&mut self, location: &Location) -> Result<(), SemanticCheckRefusal> {
        // The refused entry would have taken the counter one past the
        // current one (the actual counter a rendered diagnostic
        // names, not folded into the bound).
        let exhausted = |kind, limit: u64, actual: u64| {
            refuse(
                location,
                CheckCause::ResourceExhausted(Box::new(StageLimitCause {
                    stage: CheckingStage::Typing,
                    kind,
                    limit,
                    actual: u128::from(actual),
                    region: None,
                })),
            )
        };
        poll_cancel(self.cancel, location)?;
        if *self.nodes >= self.limits.nodes() {
            return Err(exhausted(
                CheckingLimitKind::Nodes,
                self.limits.nodes(),
                self.nodes.saturating_add(1),
            ));
        }
        *self.nodes = self.nodes.saturating_add(1);
        Ok(())
    }

    /// Check a declared type: its named declarations, reference targets, keyed
    /// element types and enum declarations.
    #[implements("FR-534-AC-1")]
    pub(crate) fn check_declared_type(
        &self,
        value_type: &ValueType,
        location: &Location,
    ) -> Result<(), SemanticCheckRefusal> {
        // `Reference<Clock>` names no declared object type, so the whole type
        // is checked with each clock reference read as a leaf of its own.
        // Ask the owner to check the original borrowed type first. This keeps
        // its fallible traversal reservation ahead of the local conversion
        // worklist and preserves the owner's native allocation request.
        let (bounds, storage) = (self.bounds(), self.storage());
        let original_check = self.scope.types.try_check_type(value_type, bounds, storage);
        if matches!(
            &original_check,
            Err(filament_semantic_value::declaration::TypeCheckError::Stopped(_))
        ) {
            return original_check
                .map_err(|failure| SemanticCheckRefusal::from_type_check(location, failure));
        }
        // Validate leaves directly instead of rebuilding an equivalent
        // ValueType, whose construction would admit storage the walk does
        // not retain; the worklist's own growth is a fallible reservation
        // (FR-534-AC-2).
        let mut pending = Vec::new();
        reserve_pending(&mut pending, 1, location)?;
        pending.push(value_type);
        if matches!(
            &original_check,
            Err(filament_semantic_value::declaration::TypeCheckError::Refused(_))
        ) {
            // The owner walk preserves the first kernel-level refusal, but
            // its compact IllTyped result does not distinguish an unresolved
            // declaration from other type mismatches. Preserve FSL's
            // existing missing-name diagnostic before rechecking collection
            // eligibility, which can otherwise mask that declaration.
            while let Some(value_type) = pending.pop() {
                match value_type {
                    ValueType::Composite(key)
                        if crate::check::step_read::identity_of_key(key).is_none() =>
                    {
                        let declared = self
                            .scope
                            .types
                            .composite(key, bounds, storage)
                            .map_err(|stop| self.stopped(location, &stop))?;
                        if declared.is_none() {
                            let name = key
                                .to_identity_text(bounds, storage)
                                .map_err(|stop| self.stopped(location, &stop))?;
                            return Err(refuse(
                                location,
                                CheckCause::MissingName(name.as_str().to_owned()),
                            ));
                        }
                    }
                    ValueType::Reference(key)
                        if self.scope.types.object_type_ref(key).is_none() =>
                    {
                        return Err(refuse(
                            location,
                            CheckCause::MissingName(key.original().node().to_owned()),
                        ));
                    }
                    ValueType::Option(payload) => {
                        reserve_pending(&mut pending, 1, location)?;
                        pending.push(payload);
                    }
                    ValueType::Collection(collection) => {
                        reserve_pending(&mut pending, 1, location)?;
                        pending.push(collection.element());
                    }
                    ValueType::Map(map) => {
                        reserve_pending(&mut pending, 2, location)?;
                        pending.push(map.key());
                        pending.push(map.values());
                    }
                    _ => {}
                }
            }
            reserve_pending(&mut pending, 1, location)?;
            pending.push(value_type);
        }
        while let Some(value_type) = pending.pop() {
            match value_type {
                ValueType::Enum(shape) => {
                    // The checker only ever builds a `ValueType::Enum` from
                    // one of `self.scope.enums`' own bindings (`Typer::name`,
                    // `resolve_named_type`), never from a caller-supplied
                    // shape, so a shape naming no admitted binding is a
                    // checker-internal mismatch, not something an author's
                    // source can trigger today. The check stays here as
                    // defense in depth, matching `Composite`/`Reference`'s
                    // own (`TypeEnvironment`-level) declaration checks.
                    if self.scope.enum_binding_of(shape).is_none()
                        && !self.scope.is_variant_shape(shape)
                    {
                        return Err(mismatch(location));
                    }
                }
                ValueType::ClockReference => {
                    // `Reference<Clock>` is the kernel's clock-place
                    // reference, a native value type with no declaration to
                    // admit (FR-230-AC-71).
                }
                ValueType::Option(payload) => {
                    reserve_pending(&mut pending, 1, location)?;
                    pending.push(payload);
                }
                ValueType::Collection(collection) => {
                    // Collection eligibility is checked before the owner
                    // descends into its element. Recheck this boundary when
                    // an earlier owner refusal (such as Reference<Clock>)
                    // might otherwise hide a separate collection refusal.
                    if original_check.is_err() {
                        self.scope
                            .types
                            .try_check_type(value_type, bounds, storage)
                            .map_err(|refusal| {
                                SemanticCheckRefusal::from_type_check(location, refusal)
                            })?;
                    }
                    reserve_pending(&mut pending, 1, location)?;
                    pending.push(collection.element());
                }
                ValueType::Map(map) => {
                    reserve_pending(&mut pending, 2, location)?;
                    pending.push(map.key());
                    pending.push(map.values());
                }
                // A successful owner walk above has already checked every
                // reference and composite. Repeat leaf checks only when the
                // owner stopped at an ordinary refusal (for example, the
                // synthetic Clock reference), so other invalid leaves
                // remain detectable without another successful full walk.
                // Step identity types retain their opaque kind and need no
                // ordinary member or profile-leaf admission here.
                ValueType::Composite(key)
                    if crate::check::step_read::identity_of_key(key).is_some() => {}
                ValueType::Reference(_) | ValueType::Composite(_) if original_check.is_err() => {
                    self.scope
                        .types
                        .try_check_type(value_type, bounds, storage)
                        .map_err(|refusal| {
                            SemanticCheckRefusal::from_type_check(location, refusal)
                        })?
                }
                ValueType::Reference(_) | ValueType::Composite(_) => {}
                ValueType::Boolean
                | ValueType::Integer
                | ValueType::Int(_)
                | ValueType::Rational(_)
                | ValueType::Decimal(_)
                | ValueType::Float(_)
                | ValueType::Quantity(_)
                | ValueType::BoundedQuantity(_)
                | ValueType::CarriedQuantity(_)
                | ValueType::Text(_)
                | ValueType::String
                | ValueType::Uuid
                | ValueType::Timestamp
                | ValueType::Bytes
                | ValueType::JsonObject => {}
                ValueType::Population(_) if original_check.is_err() => self
                    .scope
                    .types
                    .try_check_type(value_type, bounds, storage)
                    .map_err(|refusal| SemanticCheckRefusal::from_type_check(location, refusal))?,
                ValueType::Population(_) => {}
            }
        }
        Ok(())
    }

    /// Resolve a qualified type name: an alias, a record or tuple, or an enum.
    ///
    /// `pub(crate)`: `check::family::Application` (the
    /// relocated function-application checker) calls this the same way this
    /// `Typer`'s own (now deleted) `call` method did, to resolve a call's
    /// callee against a tuple-constructor type when no function signature
    /// matches.
    pub(crate) fn type_named(
        &self,
        name: &str,
        location: &Location,
    ) -> Result<ValueType, SemanticCheckRefusal> {
        super::type_form::resolve_named_type(&self.source_scope(), name, location)
    }

    /// Resolve a declared `TypeForm` (S2) to the kernel `ValueType` (E3,
    /// ADR-013 O-14/C-26). The one production entry into
    /// [`super::type_form::resolve_type_form`], which [`Self::type_named`]
    /// above's [`super::type_form::resolve_named_type`] also backs for the
    /// qualified-name case.
    pub(crate) fn resolve_type(
        &self,
        form: &fsl_forms::TypeForm,
        location: &Location,
    ) -> Result<ValueType, SemanticCheckRefusal> {
        super::type_form::resolve_type_form(&self.source_scope(), form, location).map_err(
            |mut refusal| {
                if let CheckCause::MissingQualifiedName(name) = refusal.cause.as_mut() {
                    if let Some(qualifier) = self.missing_domain_qualifier(name) {
                        *name = qualifier;
                    }
                }
                refusal
            },
        )
    }

    fn element_type(&self, collection: &NodeDraft) -> Result<ValueType, SemanticCheckRefusal> {
        match &collection.value_type {
            ValueType::Collection(collection_type) => {
                self.copy_type(collection_type.element(), &collection.location)
            }
            _ => Err(mismatch(&collection.location)),
        }
    }

    /// `absent`: the absent option of the `Option<T>` its context expects
    /// (FR-230 "Presence bit"; STD-493 ruling: an `absent` option literal
    /// typed by context). With no expected type it is ambiguous; where no
    /// option is expected it is a type mismatch.
    fn absent_literal(
        &self,
        hint: Option<&ValueType>,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        match hint {
            None => Err(SemanticCheckRefusal::ill_typed(
                location,
                IllTypedCause::AmbiguousLiteral,
            )),
            Some(ValueType::Option(payload)) => {
                let none = filament_exact::OptionValue::construct(
                    self.copy_type(payload.payload(), location)?,
                    None,
                    self.bounds(),
                    self.storage(),
                );
                Ok(node(
                    NodeKind::Literal(CheckedLiteral(self.completed(none, location)?)),
                    ValueType::Option(payload.clone()),
                    location,
                ))
            }
            Some(_) => Err(mismatch(location)),
        }
    }

    fn rational_literal(
        &self,
        numerator: &fsl_forms::IntegerLiteral,
        denominator: &fsl_forms::IntegerLiteral,
        hint: Option<&ValueType>,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let domain = match hint {
            None => {
                return Err(SemanticCheckRefusal::ill_typed(
                    location,
                    IllTypedCause::AmbiguousLiteral,
                ));
            }
            Some(ValueType::Rational(domain)) => domain,
            Some(_) => return Err(mismatch(location)),
        };
        // FR-039: a zero denominator is refused before any normalization work;
        // the normalization (a gcd over both written integers) is then bounded
        // by their bit length against `s3.rational_bits`, so exhausting it is
        // resource incompleteness and never a value (FR-039-AC-5).
        if denominator.as_str() == "0" {
            return Err(refuse(location, CheckCause::Unproved(Obligation::Nonzero)));
        }
        let rational = self.exec.rational_bounds();
        let (bounds, storage) = (&rational, self.storage());
        let stopped = |stop| self.exec.rational_stop_refusal(location, &stop);
        let numerator = numerator.to_integer(bounds, storage).map_err(stopped)?;
        let denominator = denominator.to_integer(bounds, storage).map_err(stopped)?;
        let value =
            Rational::from_parts(&numerator, &denominator, bounds, storage).map_err(stopped)?;
        let ops = super::exact_ops::Exact::new(bounds, storage);
        if !ops.contains_rational(domain, &value).map_err(stopped)? {
            return Err(refuse(
                location,
                CheckCause::Unproved(Obligation::RationalRange),
            ));
        }
        Ok(node(
            NodeKind::Literal(CheckedLiteral(Value::Rational(value))),
            ValueType::Rational(
                domain
                    .checked_copy(self.bounds(), storage)
                    .map_err(|stop| self.stopped(location, &stop))?,
            ),
            location,
        ))
    }

    /// `decimal(c, s)`: the decimal of coefficient `c` and scale `s` as
    /// written, typed by its unique expected `Decimal[..]` type (FR-104-AC-13,
    /// FR-104-AC-16). With no expected type it is ambiguous; where no decimal
    /// is expected it is a type mismatch. A literal that is not a member of
    /// that type by value (FSpec FR-140: membership scale `max(s, smin)`,
    /// membership coefficient the exact integer at that scale) is a type
    /// mismatch at check time, before any charge (FSpec FR-140-AC-8).
    fn decimal_literal(
        &self,
        coefficient: &fsl_forms::IntegerLiteral,
        scale: u32,
        hint: Option<&ValueType>,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let domain = match hint {
            None => {
                return Err(SemanticCheckRefusal::ill_typed(
                    location,
                    IllTypedCause::AmbiguousLiteral,
                ));
            }
            Some(ValueType::Decimal(domain)) => domain,
            Some(_) => return Err(mismatch(location)),
        };
        // The literal scale limits come before membership: a zero coefficient
        // is a member whatever its written scale, and the literal keeps that
        // scale as written, so its wire spelling is bounded (FR-093 steps 2
        // and 3).
        let limits = self.scope.decimal_literal_limits;
        let written = u64::from(scale);
        let exhausted = |kind, limit: u64, actual: u64| {
            refuse(
                location,
                CheckCause::ResourceExhausted(Box::new(StageLimitCause {
                    stage: CheckingStage::Typing,
                    kind,
                    limit,
                    actual: u128::from(actual),
                    region: None,
                })),
            )
        };
        if written > limits.scale {
            return Err(exhausted(
                CheckingLimitKind::DecimalLiteralScale,
                limits.scale,
                written,
            ));
        }
        let total = self.scope.decimal_literal_total.add(written);
        if total > limits.total {
            return Err(exhausted(
                CheckingLimitKind::DecimalLiteralScaleTotal,
                limits.total,
                total,
            ));
        }
        let (bounds, storage) = (self.bounds(), self.storage());
        let stopped = |stop| self.stopped(location, &stop);
        let coefficient = coefficient.to_integer(bounds, storage).map_err(stopped)?;
        let value =
            Decimal::from_coefficient(coefficient, scale, bounds, storage).map_err(stopped)?;
        if !domain
            .try_contains(&value, bounds, storage)
            .map_err(stopped)?
        {
            return Err(mismatch(location));
        }
        Ok(node(
            NodeKind::Literal(CheckedLiteral(Value::Decimal(value))),
            ValueType::Decimal(domain.checked_copy(bounds, storage).map_err(stopped)?),
            location,
        ))
    }

    /// `protocol <target>` (FR-218): the unit's protocol declaration the
    /// written name resolves to, once, in the unit's own scope. The
    /// reference is typed `Boolean`, the semantic type every protocol node
    /// carries. A name no declaration of the unit holds is `missing-name`
    /// (an import or a qualified name offers no local protocol); a name that
    /// resolves to a function or a type is `operator-ineligible`.
    fn protocol_reference(
        &self,
        target: &str,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        if let Some(protocol) = self.scope.protocol_named(target) {
            return Ok(node(
                NodeKind::ProtocolReference { protocol },
                ValueType::Boolean,
                location,
            ));
        }
        if self.signatures.declares(target) || self.scope.declares_type(target) {
            return Err(ineligible(location));
        }
        Err(refuse(location, CheckCause::MissingName(target.to_owned())))
    }

    fn name(
        &self,
        name: &str,
        expected: Option<&ValueType>,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        if let Some(local) = self.local(name) {
            return Ok(node(
                NodeKind::Local(local.slot),
                self.copy_type(&local.value_type, location)?,
                location,
            ));
        }
        if let Some((operation, parameter)) = name.rsplit_once("::") {
            if self
                .state
                .as_ref()
                .and_then(|state| state.authored_operation.as_deref())
                == Some(operation)
            {
                if let Some(local) = self
                    .locals
                    .iter()
                    .rev()
                    .find(|local| local.name == parameter && local.kind == LocalKind::Parameter)
                {
                    return Ok(node(
                        NodeKind::Local(local.slot),
                        self.copy_type(&local.value_type, location)?,
                        location,
                    ));
                }
            }
        }
        let members: Vec<(&EnumBinding, &EnumValue)> =
            if self.source_scope().domain_qualifier(name).is_some() {
                Vec::new()
            } else {
                self.scope.enum_members_named(name).collect()
            };
        match members.as_slice() {
            [(binding, member)] => {
                if let (Some(query), Some(spans)) = (&self.scope.authoring, self.authoring_spans) {
                    if let Some(span) = spans.span_at(location) {
                        query.record_use(span, || {
                            super::authoring::Target::EnumCase(
                                binding.declaration.key(),
                                member.member(),
                            )
                        });
                    }
                }
                // ADR-013 O-14/OQ-D: the literal's rank is its case's own
                // canonical position, never a value this site invents --
                // `member.position()` is exactly that, verified at
                // `AdmittedEnumDeclaration::admit_member` (`value/enumeration.rs`).
                let value = enum_value(binding, member, self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(location, &stop))?;
                Ok(node(
                    NodeKind::Literal(CheckedLiteral(value)),
                    ValueType::Enum(binding.shape()),
                    location,
                ))
            }
            [] => self.variant_case(name, expected, location),
            _ => Err(refuse(
                location,
                CheckCause::AmbiguousName {
                    name: name.to_owned(),
                    loci: vec![location.clone()],
                },
            )),
        }
    }

    /// A name no local or enum binds: a case of a variant type (FR-360
    /// item 4), a case the type does not declare, a bare case name where a
    /// variant value is expected, which is no variant value, or a name nothing
    /// binds.
    #[implements("FR-360-AC-4")]
    #[implements("FR-360-AC-5")]
    #[implements("FR-317-AC-6")]
    #[implements("FR-103-AC-15", "FR-366-AC-13", "FSpec-FR-470-AC-3")]
    fn variant_case(
        &self,
        name: &str,
        expected: Option<&ValueType>,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let names = self.source_scope();
        if let Some((shape, member)) = names.variant_case_named(name) {
            let rank = u32::try_from(member.position())
                .expect("an admitted variant type has far fewer than u32::MAX members");
            let member =
                EnumMember::construct(member.variant(), rank, self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(location, &stop))?;
            return Ok(node(
                NodeKind::Literal(CheckedLiteral(Value::Enum(member))),
                ValueType::Enum(shape),
                location,
            ));
        }
        if let Some((type_name, case)) = name.rsplit_once("::") {
            if let Some(declared) = names.variant_type_named(type_name) {
                let owner = declared
                    .name()
                    .rsplit("::")
                    .next()
                    .unwrap_or(declared.name())
                    .to_owned();
                return Err(refuse(
                    location,
                    CheckCause::UndeclaredVariantCase {
                        owner,
                        case: case.to_owned(),
                    },
                ));
            }
            if names.domain_qualifier(name).is_none() && self.scope.names_enum(type_name) {
                // FR-317-AC-6 gives source enum members the same diagnostic
                // as undeclared model variant cases.
                return Err(refuse(
                    location,
                    CheckCause::UndeclaredVariantCase {
                        owner: type_name.to_owned(),
                        case: case.to_owned(),
                    },
                ));
            }
            if let Some(owner) = names.domain_qualifier(name) {
                if let Some((_, member)) = type_name.split_once("::") {
                    return Err(refuse(
                        location,
                        CheckCause::MissingName(format!("ix://{}/{member}", owner.package)),
                    ));
                }
            }
        }
        if self.signatures.declares(name)
            || (self.scope.is_variant_case_name(name)
                && matches!(expected, Some(ValueType::Enum(shape)) if self.scope.is_variant_shape(shape)))
        {
            return Err(mismatch(location));
        }
        Err(refuse(location, CheckCause::MissingName(name.to_owned())))
    }

    /// `left = right` or `left != right` over its two typed operands. The
    /// pair is first checked with the operands as written, so a conversion
    /// is admitted or refused as such; the stored equality then compares the
    /// operands as they are typed, a converted operand being its own
    /// `ConvertScalar` node.
    #[implements("FSpec-FR-322-AC-481", "FSpec-FR-828-AC-2")]
    fn equality(
        &mut self,
        operator: EqualityOperator,
        left: TypedOperand,
        right: TypedOperand,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        if matches!(&left.node.value_type, ValueType::CarriedQuantity(_))
            || matches!(&right.node.value_type, ValueType::CarriedQuantity(_))
        {
            return Err(mismatch(location));
        }
        // FR-359 item 4: FR-208 gives an event type no equality, so an
        // operand holding one is ineligible, not compared.
        let reaches_event = |value_type| {
            self.scope
                .reaches_event(value_type, self.bounds(), self.storage())
                .map_err(|stop| self.stopped(location, &stop))
        };
        if reaches_event(&left.node.value_type)? || reaches_event(&right.node.value_type)? {
            return Err(ineligible(location));
        }
        let mismatch_operator = match operator {
            EqualityOperator::Equal => fsl_forms::BinaryOperator::Equal,
            EqualityOperator::NotEqual => fsl_forms::BinaryOperator::NotEqual,
        };
        if matches!(&left.node.value_type, ValueType::Float(_))
            || matches!(&right.node.value_type, ValueType::Float(_))
        {
            let same_float_type = matches!(
                (&left.node.value_type, &right.node.value_type),
                (ValueType::Float(left), ValueType::Float(right)) if left == right
            );
            if !same_float_type || left.converts() || right.converts() {
                return Err(operand_mismatch(
                    location,
                    mismatch_operator,
                    self.copy_type(&left.node.value_type, location)?,
                    self.copy_type(&right.node.value_type, location)?,
                ));
            }
        }
        if let (ValueType::Float(left_type), ValueType::Float(right_type)) =
            (&left.node.value_type, &right.node.value_type)
        {
            if left_type != right_type || left.converts() || right.converts() {
                return Err(mismatch(location));
            }
            let mut operand_type_facts = Vec::new();
            for (operand_position, operand) in [(0, &left), (1, &right)] {
                operand_type_facts.push(super::ir::EqualityOperandTypeFact {
                    operand_position,
                    role: super::ir::EqualityUnitOperandRole::Source,
                    value_type: self.copy_type(operand.source_type(), location)?,
                });
            }
            let producer = EqualityProducerData {
                operator,
                schedule: filament_semantic_value::declaration::EqualitySchedule::Float,
                authored_operands: [
                    left.operand(self, OperandRole::Authored)?,
                    right.operand(self, OperandRole::Authored)?,
                ],
                compared_operands: [
                    left.operand(self, OperandRole::Stored)?,
                    right.operand(self, OperandRole::Stored)?,
                ],
                operand_type_facts,
                units: UnitTable::default(),
                unit_type_facts: Vec::new(),
                enum_members: EnumMemberIndex::default(),
            };
            let mut equal = node(
                NodeKind::IeeeNumericEquality(self.push(left.node), self.push(right.node)),
                ValueType::Boolean,
                location,
            );
            equal.equality_producer = Some(
                filament_exact::StorageBox::admitted(producer, self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(&equal.location, &stop))?,
            );
            return Ok(if operator == EqualityOperator::Equal {
                equal
            } else {
                node(
                    NodeKind::Not(self.push(equal)),
                    ValueType::Boolean,
                    location,
                )
            });
        }
        // FR-495-AC-24: two integer operands that both lower at the builtin
        // `Integer` node (an integer division, or a control node over one) are
        // compared as that node, never as their checked intervals, so
        // `n mod 3 = n mod 2` checks. An operand converted or of another type
        // keeps the equality matrix.
        let (mut left, mut right) = (left, right);
        if self.equality_operand_lowers_as_integer(&left)
            && self.equality_operand_lowers_as_integer(&right)
        {
            left.compare_as_integer();
            right.compare_as_integer();
        }
        // FSpec FR-828 "Identities and types": a step identity (bare or `Option`) is
        // compared only with an identity of the same kind. Both routes retain
        // the declared identity type in their checked equality operands.
        let identity_of = |operand: &TypedOperand| {
            let value_type = match &operand.node.value_type {
                ValueType::Option(payload) => payload.as_ref(),
                other => other,
            };
            crate::check::step_read::identity_of_type(value_type)
        };
        match (identity_of(&left), identity_of(&right)) {
            (None, None) => {}
            (Some(left_kind), Some(right_kind))
                if left_kind == right_kind && !left.converts() && !right.converts() => {}
            _ => return Err(mismatch(location)),
        }
        let conversion_location = if left.converts() {
            Some(&left.node.location)
        } else if right.converts() {
            Some(&right.node.location)
        } else {
            None
        };
        let check = |role: OperandRole| {
            self.scope
                .types
                .check_equality_in(
                    &self.units,
                    operator,
                    left.operand(self, role)?,
                    right.operand(self, role)?,
                    &|shape: &EnumShape, bounds, storage| {
                        self.scope.enum_members_of(shape, bounds, storage)
                    },
                    self.bounds(),
                    self.storage(),
                )
                .map_err(|error| match error {
                    // A type mismatch discovered while admitting an explicit
                    // equality conversion belongs to that conversion operand,
                    // whose target is part of the authored operation. Keep
                    // other equality refusals at the equality expression.
                    filament_semantic_value::declaration::EqualityCheckError::IllTyped(refusal) => {
                        let refusal_location = if refusal.cause == IllTypedCause::TypeMismatch {
                            conversion_location.unwrap_or(location)
                        } else {
                            location
                        };
                        SemanticCheckRefusal::from_ill_typed(refusal_location, refusal)
                    }
                    filament_semantic_value::declaration::EqualityCheckError::Stopped(stop) => {
                        self.stopped(location, &stop)
                    }
                })
        };
        let mut checked = check(OperandRole::Checked)?;
        if left.stores_differently() || right.stores_differently() {
            checked = check(OperandRole::Stored)?;
        }
        let mut units = UnitTable::default();
        for value_type in [
            left.source_type(),
            &left.node.value_type,
            right.source_type(),
            &right.node.value_type,
        ] {
            if let Some(unit_id) = quantity_unit(value_type).cloned() {
                let unit = self
                    .units
                    .get(unit_id.clone())
                    .ok_or_else(|| SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::UnheldUnit(
                            unit_id,
                        )))),
                    })?;
                let unit = unit
                    .checked_copy(self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(location, &stop))?;
                units
                    .insert(unit, self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(location, &stop))?
                    .map_err(|refusal| SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::Identity(refusal)),
                    })?;
            }
        }
        let mut unit_type_facts = Vec::new();
        let mut operand_type_facts = Vec::new();
        for (operand_position, operand) in [(0, &left), (1, &right)] {
            let (source, target) = operand.equality_type_facts();
            let source = (source, super::ir::EqualityUnitOperandRole::Source);
            let target =
                target.map(|ty| (ty, super::ir::EqualityUnitOperandRole::ConversionTarget));
            for (value_type, role) in std::iter::once(source).chain(target) {
                if let Some(unit_id) = quantity_unit(value_type).cloned() {
                    if !units.ids().any(|held| held == unit_id) {
                        return Err(SemanticCheckRefusal {
                            location: location.clone(),
                            cause: Box::new(CheckCause::InternalFault(Box::new(
                                KeyFault::UnheldUnit(unit_id),
                            ))),
                        });
                    }
                    unit_type_facts.push(super::ir::EqualityUnitTypeFact {
                        operand_position,
                        role,
                        unit_id,
                        value_type: self.copy_type(value_type, location)?,
                    });
                }
                operand_type_facts.push(super::ir::EqualityOperandTypeFact {
                    operand_position,
                    role,
                    value_type: self.copy_type(value_type, location)?,
                });
            }
        }
        let producer = EqualityProducerData {
            operator,
            schedule: checked.schedule(),
            authored_operands: [
                left.operand(self, OperandRole::Authored)?,
                right.operand(self, OperandRole::Authored)?,
            ],
            compared_operands: [
                left.operand(self, OperandRole::Stored)?,
                right.operand(self, OperandRole::Stored)?,
            ],
            operand_type_facts,
            units,
            unit_type_facts,
            enum_members: match (checked.schedule(), &left.node.value_type) {
                (
                    filament_semantic_value::declaration::EqualitySchedule::Enum,
                    ValueType::Enum(shape),
                ) => self
                    .scope
                    .enum_members_of(shape, self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(location, &stop))?,
                _ => EnumMemberIndex::default(),
            },
        };
        let (left, right) = (left.node, right.node);
        let mut equality = node(
            NodeKind::Equality(
                operator,
                Arc::new(checked),
                self.push(left),
                self.push(right),
            ),
            ValueType::Boolean,
            location,
        );
        equality.equality_producer = Some(
            filament_exact::StorageBox::admitted(producer, self.bounds(), self.storage())
                .map_err(|stop| self.stopped(&equality.location, &stop))?,
        );
        Ok(equality)
    }

    /// An ordering over its two typed operands.
    fn ordering(
        &mut self,
        operator: OrderingOperator,
        left: NodeDraft,
        right: NodeDraft,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        if matches!(left.value_type, ValueType::Float(_))
            || matches!(right.value_type, ValueType::Float(_))
        {
            return self.float_ordering(operator, left, right, location);
        }
        let kind = match (&left.value_type, &right.value_type) {
            (l, r) if is_integer(l) && is_integer(r) => OrderedKind::Integers,
            (ValueType::Rational(_), ValueType::Rational(_)) => OrderedKind::Rationals,
            (ValueType::Decimal(_), ValueType::Decimal(_)) => OrderedKind::Decimals,
            (ValueType::Enum(l), ValueType::Enum(r)) if l == r => {
                // ADR-013 O-14: the shape itself carries whether its
                // declaration selects `ordered enum` semantics, so this
                // needs no `scope.enums` lookup (FR-141-AC-5).
                if !l.is_ordered() {
                    return Err(ineligible(location));
                }
                OrderedKind::Enums
            }
            (ValueType::Text(l), ValueType::Text(r)) => {
                if l.profile() != r.profile() {
                    return Err(mismatch(location));
                }
                OrderedKind::Texts
            }
            (l, r) if uncarried_quantity_unit(l).is_some() && uncarried_quantity_unit(r).is_some() => {
                let (Some(l), Some(r)) = (uncarried_quantity_unit(l).and_then(|id| self.units.get(id.clone())), uncarried_quantity_unit(r).and_then(|id| self.units.get(id.clone()))) else {
                    return Err(mismatch(location));
                };
                check_comparable(l, r, self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(location, &stop))?
                    .map_err(|refusal| SemanticCheckRefusal::from_ill_typed(location, refusal))?;
                OrderedKind::Quantities
            }
            (ValueType::Boolean, ValueType::Boolean)
            | (ValueType::Option(_), ValueType::Option(_))
            | (ValueType::Composite(_), ValueType::Composite(_))
            | (ValueType::Collection(_), ValueType::Collection(_))
            | (ValueType::Reference(_), ValueType::Reference(_))
            // FR-1040: two place ids have equality and no order.
            | (ValueType::ClockReference, ValueType::ClockReference)
            // FR-056 "Unit-language equality on native String, UUID and
            // Timestamp": their key order is a representation order, not an
            // ordering capability.
            | (ValueType::String, ValueType::String)
            | (ValueType::Uuid, ValueType::Uuid)
            | (ValueType::Timestamp, ValueType::Timestamp) => return Err(ineligible(location)),
            (ValueType::Bytes, ValueType::Bytes)
            | (ValueType::JsonObject, ValueType::JsonObject) => return Err(ineligible(location)),
            _ => return Err(mismatch(location)),
        };
        Ok(node(
            NodeKind::Order(operator, kind, self.push(left), self.push(right)),
            ValueType::Boolean,
            location,
        ))
    }

    /// FR-397 "Comparison": an ordering over two operands of one float type
    /// is the IEEE quiet comparison, a Boolean composition of
    /// `numericEqual` and `totalOrder`. With `N(x)` for `numericEqual(x, x)`,
    /// `a < b` is `N(a) and N(b) and (totalOrder(a, b) and not
    /// numericEqual(a, b))` and `a <= b` is `N(a) and N(b) and
    /// (totalOrder(a, b) or numericEqual(a, b))`; `a > b` and `a >= b` are
    /// `b < a` and `b <= a` over the same operand nodes.
    fn float_ordering(
        &mut self,
        operator: OrderingOperator,
        left: NodeDraft,
        right: NodeDraft,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let (ValueType::Float(left_type), ValueType::Float(right_type)) =
            (&left.value_type, &right.value_type)
        else {
            return Err(operand_mismatch(
                location,
                ordering_binary_operator(operator),
                self.copy_type(&left.value_type, location)?,
                self.copy_type(&right.value_type, location)?,
            ));
        };
        if left_type != right_type {
            return Err(operand_mismatch(
                location,
                ordering_binary_operator(operator),
                self.copy_type(&left.value_type, location)?,
                self.copy_type(&right.value_type, location)?,
            ));
        }
        // Each operand is evaluated once and read by every part of the
        // composition: an operand that is not already a slot read or a
        // literal is bound by a `let` around the composition, the left one
        // outermost so evaluation keeps source order.
        let mut bindings = Vec::new();
        let mut operand = |this: &mut Self, operand: NodeDraft| {
            if matches!(operand.kind, NodeKind::Local(_) | NodeKind::Literal(_)) {
                return Ok(this.push(operand));
            }
            let value_type = this.copy_type(&operand.value_type, location)?;
            let value = this.push(operand);
            let slot = this.fresh_slot("#ieee_operand");
            bindings.push((slot, value));
            Ok::<_, SemanticCheckRefusal>(this.push(node(
                NodeKind::Local(slot),
                value_type,
                location,
            )))
        };
        let (left, right) = (operand(self, left)?, operand(self, right)?);
        let (lesser, greater, strict) = match operator {
            OrderingOperator::Less => (left, right, true),
            OrderingOperator::LessOrEqual => (left, right, false),
            OrderingOperator::Greater => (right, left, true),
            OrderingOperator::GreaterOrEqual => (right, left, false),
        };
        let boolean = |this: &mut Self, kind| this.push(node(kind, ValueType::Boolean, location));
        let part = |this: &mut Self, kind| this.push(node(kind, ValueType::Boolean, location));
        let lesser_ordinary = part(self, NodeKind::IeeeNumericEquality(lesser, lesser));
        let greater_ordinary = part(self, NodeKind::IeeeNumericEquality(greater, greater));
        let both_ordinary = boolean(
            self,
            NodeKind::Connective(
                Connective::And,
                ConnectiveOrigin::Synthesized,
                lesser_ordinary,
                greater_ordinary,
            ),
        );
        let precedes = boolean(
            self,
            NodeKind::IeeeTotalOrder(OrderedKind::Float, lesser, greater),
        );
        let equal = part(self, NodeKind::IeeeNumericEquality(lesser, greater));
        let relation = if strict {
            let apart = boolean(self, NodeKind::Not(equal));
            boolean(
                self,
                NodeKind::Connective(
                    Connective::And,
                    ConnectiveOrigin::Synthesized,
                    precedes,
                    apart,
                ),
            )
        } else {
            boolean(
                self,
                NodeKind::Connective(
                    Connective::Or,
                    ConnectiveOrigin::Synthesized,
                    precedes,
                    equal,
                ),
            )
        };
        let mut composed = node(
            NodeKind::Connective(
                Connective::And,
                ConnectiveOrigin::Synthesized,
                both_ordinary,
                relation,
            ),
            ValueType::Boolean,
            location,
        );
        for (slot, value) in bindings.into_iter().rev() {
            let body = self.push(composed);
            composed = node(
                NodeKind::Let {
                    slot,
                    name: self.slot_name(slot, location)?,
                    value,
                    body,
                },
                ValueType::Boolean,
                location,
            );
        }
        Ok(composed)
    }

    /// A slot that no source name can read, for a value the checker binds
    /// itself. Its declared name is the fixed text `name`, which begins with
    /// `#` so no source identifier can take it (FR-397 "Operand binders").
    fn fresh_slot(&mut self, name: &str) -> Slot {
        let slot = self.slots;
        self.slots = self.slots.saturating_add(1);
        self.slot_names.push(name.to_owned());
        slot
    }

    /// `left op right` for `+`, `-`, `*` and `/`, over its two typed
    /// operands. Both operands are of one numeric family; mixing families
    /// needs an explicit conversion.
    #[implements("FR-104-AC-12")]
    #[implements("FR-104-AC-13")]
    #[implements("FR-104-AC-16")]
    #[implements("FSpec-FR-140-AC-7")]
    #[implements("FR-495-AC-6", "FR-495-AC-9")]
    fn arithmetic(
        &mut self,
        operator: ArithmeticOperator,
        left: NodeDraft,
        right: NodeDraft,
        hint: Option<&ValueType>,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let left_type = self.copy_type(&left.value_type, location)?;
        let right_type = self.copy_type(&right.value_type, location)?;
        let exact = super::exact_ops::Exact::new(self.bounds(), self.storage());
        let left_literal = super::facts::rational_literal_domain(&left.kind, exact)
            .map_err(|stop| self.stopped(location, &stop))?;
        let right_literal = super::facts::rational_literal_domain(&right.kind, exact)
            .map_err(|stop| self.stopped(location, &stop))?;
        let (left_box, right_box) = (self.push(left), self.push(right));
        let (kind, value_type) = match (&left_type, &right_type, operator) {
            (
                ValueType::Quantity(unit),
                factor,
                ArithmeticOperator::Multiply | ArithmeticOperator::Divide,
            ) if is_exact_quantity_factor(factor) => {
                let Some(quantity_unit) = self.units.get(unit.clone()) else {
                    return Err(mismatch(location));
                };
                if matches!(quantity_unit, QuantityUnit::Declared(unit) if unit.is_affine()) {
                    return Err(mismatch(location));
                }
                (
                    if operator == ArithmeticOperator::Divide {
                        NodeKind::QuantityScaleDiv {
                            quantity: left_box,
                            factor: right_box,
                        }
                    } else {
                        NodeKind::QuantityScale {
                            quantity: left_box,
                            factor: right_box,
                        }
                    },
                    ValueType::Quantity(unit.clone()),
                )
            }
            (factor, ValueType::Quantity(unit), ArithmeticOperator::Multiply)
                if is_exact_quantity_factor(factor) =>
            {
                let Some(quantity_unit) = self.units.get(unit.clone()) else {
                    return Err(mismatch(location));
                };
                if matches!(quantity_unit, QuantityUnit::Declared(unit) if unit.is_affine()) {
                    return Err(mismatch(location));
                }
                (
                    NodeKind::QuantityScale {
                        quantity: right_box,
                        factor: left_box,
                    },
                    ValueType::Quantity(unit.clone()),
                )
            }
            (l, r, ArithmeticOperator::Divide) if is_integer(l) && is_integer(r) => match hint {
                Some(ValueType::Rational(domain)) if self.complete_value => {
                    let copy = || {
                        domain
                            .checked_copy(self.bounds(), self.storage())
                            .map_err(|stop| self.stopped(location, &stop))
                    };
                    (
                        NodeKind::Divide {
                            left: left_box,
                            right: right_box,
                            domain: copy()?,
                        },
                        ValueType::Rational(copy()?),
                    )
                }
                Some(ValueType::Rational(_)) => {
                    return Err(refuse(
                        location,
                        CheckCause::ProfileProhibitedOperator(BinaryOperator::Divide),
                    ));
                }
                Some(_) | None => {
                    return Err(operand_mismatch(
                        location,
                        BinaryOperator::Divide,
                        left_type,
                        right_type,
                    ));
                }
            },
            (l, r, _) if is_integer(l) && is_integer(r) => {
                // `Divide` is taken by the preceding arm; naming it here keeps
                // a later change from silently lowering `/` as `*`.
                let integer = match operator {
                    ArithmeticOperator::Add => Arithmetic::Add,
                    ArithmeticOperator::Subtract => Arithmetic::Subtract,
                    ArithmeticOperator::Multiply => Arithmetic::Multiply,
                    ArithmeticOperator::Divide => return Err(ineligible(location)),
                };
                (
                    NodeKind::Arithmetic(integer, left_box, right_box),
                    ValueType::Integer,
                )
            }
            (ValueType::Rational(l), ValueType::Rational(r), _) => {
                let domain = match hint {
                    Some(ValueType::Rational(expected)) => expected
                        .checked_copy(self.bounds(), self.storage())
                        .map_err(|stop| self.stopped(location, &stop))?,
                    _ => left_literal
                        .as_ref()
                        .unwrap_or(l)
                        .result_of(
                            operator,
                            right_literal.as_ref().unwrap_or(r),
                            self.bounds(),
                            self.storage(),
                        )
                        .map_err(|stop| self.stopped(location, &stop))?,
                };
                (
                    NodeKind::Rational {
                        operator,
                        left: left_box,
                        right: right_box,
                        domain: domain
                            .checked_copy(self.bounds(), self.storage())
                            .map_err(|stop| self.stopped(location, &stop))?,
                    },
                    ValueType::Rational(domain),
                )
            }
            (ValueType::Decimal(left_decimal), ValueType::Decimal(right_decimal), _) => {
                if left_decimal != right_decimal {
                    return Err(mismatch(location));
                }
                let target = match hint {
                    Some(ValueType::Decimal(target)) if target == left_decimal => target,
                    Some(ValueType::Decimal(_)) => return Err(mismatch(location)),
                    Some(_) => return Err(mismatch(location)),
                    // No expected type: decimal operands and result share one
                    // named type (FSpec FR-140-AC-7), so `+`, `-`, `*` and `/`
                    // are typed by their operands' type wherever they are
                    // written (FR-104). A literal operand took its peer's type.
                    None => left_decimal,
                };
                let copy = || {
                    target
                        .checked_copy(self.bounds(), self.storage())
                        .map_err(|stop| self.stopped(location, &stop))
                };
                (
                    NodeKind::Decimal {
                        operator,
                        left: left_box,
                        right: right_box,
                        target: copy()?,
                    },
                    ValueType::Decimal(copy()?),
                )
            }
            (ValueType::Float(l), ValueType::Float(r), _) => {
                if l != r {
                    return Err(mismatch(location));
                }
                if self.scope.ieee_profile.is_none() {
                    return Err(refuse(location, CheckCause::IeeeProfileNotAdmitted));
                }
                (
                    NodeKind::Ieee(operator, l.rounding(), left_box, right_box),
                    ValueType::Float(*l),
                )
            }
            (l, r, _)
                if matches!((l, r), (ValueType::Quantity(_), ValueType::Quantity(_)))
                    || operator == ArithmeticOperator::Add
                        && uncarried_quantity_unit(l).is_some()
                        && uncarried_quantity_unit(r).is_some() =>
            {
                let operation = match operator {
                    ArithmeticOperator::Add => UnitOperation::Add,
                    ArithmeticOperator::Subtract => UnitOperation::Subtract,
                    ArithmeticOperator::Multiply => UnitOperation::Multiply,
                    ArithmeticOperator::Divide => UnitOperation::Divide,
                };
                let (Some(l), Some(r)) = (
                    uncarried_quantity_unit(l).and_then(|id| self.units.get(id.clone())),
                    uncarried_quantity_unit(r).and_then(|id| self.units.get(id.clone())),
                ) else {
                    return Err(mismatch(location));
                };
                let (bounds, storage) = (self.exec.bounds(), self.exec.storage());
                let stopped = |stop| super::stage_exec::stop_refusal(location, &stop);
                let unit = result_unit(operation, l, r, bounds, storage)
                    .map_err(stopped)?
                    .map_err(|refusal| SemanticCheckRefusal::from_ill_typed(location, refusal))?;
                let unit = IdentifiedUnit::new(unit, self.exec.canonical_limits(), bounds, storage)
                    .map_err(stopped)?
                    .map_err(|refusal| SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::Identity(refusal)),
                    })?;
                let unit = self.units.form(unit, bounds, storage).map_err(stopped)?;
                (
                    NodeKind::Quantity(operator, left_box, right_box),
                    ValueType::Quantity(unit),
                )
            }
            _ if matches!(left_type, ValueType::Bytes | ValueType::JsonObject)
                && left_type == right_type =>
            {
                return Err(ineligible(location));
            }
            _ => {
                let operator = match operator {
                    ArithmeticOperator::Add => BinaryOperator::Add,
                    ArithmeticOperator::Subtract => BinaryOperator::Subtract,
                    ArithmeticOperator::Multiply => BinaryOperator::Multiply,
                    ArithmeticOperator::Divide => BinaryOperator::Divide,
                };
                return Err(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::OperandTypeMismatch {
                        operator,
                        left_type: Box::new(left_type),
                        right_type: Box::new(right_type),
                    }),
                });
            }
        };
        Ok(node(kind, value_type, location))
    }

    /// `operand ^ exponent` over a typed quantity operand and its exponent
    /// literal (FR-093 "Integer power"): a non-affine quantity, the result in
    /// the compound unit with every root exponent multiplied by `exponent`.
    /// The unit is the quantity core's own: the power is typed against a
    /// probe quantity under a context that admits no work, so only the
    /// type-time half of the operation runs (FSpec FR-142 "integer power").
    fn power(
        &mut self,
        operand: NodeDraft,
        exponent: Integer,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let unit = match &operand.value_type {
            ValueType::Quantity(unit) => unit.clone(),
            // FR-497: a carried quantity is refused at the expression.
            ValueType::CarriedQuantity(_) => return Err(mismatch(location)),
            _ => return Err(mismatch(&location.child(0))),
        };
        // An affine base is the only type-time refusal of a power.
        let result =
            self.probe_quantity_unit(&unit, Some(&exponent), &location.child(0), location)?;
        let unit = self
            .units
            .form(result, self.exec.bounds(), self.exec.storage())
            .map_err(|stop| super::stage_exec::stop_refusal(location, &stop))?;
        let base = self.push(operand);
        let exponent = self.push(node(
            NodeKind::Literal(CheckedLiteral(Value::Integer(exponent))),
            ValueType::Integer,
            location,
        ));
        Ok(node(
            NodeKind::QuantityPower(base, exponent),
            ValueType::Quantity(unit),
            location,
        ))
    }

    /// Whether `object` conforms to `owner` under the pass's bounds.
    fn conforms_to(
        &self,
        object: &EffectiveId,
        owner: &EffectiveId,
        location: &Location,
    ) -> Result<bool, SemanticCheckRefusal> {
        self.scope
            .types
            .conforms(object, owner, self.bounds(), self.storage())
            .map_err(|stop| self.stopped(location, &stop))
    }

    /// The unit `-q` (no `exponent`) or `q ^ exponent` yields for a quantity
    /// `q` of `unit`, typed against a probe quantity of magnitude one under
    /// the pass's bounds (FSpec FR-142): an affine unit is ineligible, a unit
    /// the pass does not hold is a mismatch at `missing`.
    fn probe_quantity_unit(
        &self,
        unit: &filament_exact::UnitId,
        exponent: Option<&Integer>,
        missing: &Location,
        location: &Location,
    ) -> Result<IdentifiedUnit, SemanticCheckRefusal> {
        let (bounds, storage) = (self.exec.bounds(), self.exec.storage());
        let stopped = |stop| super::stage_exec::stop_refusal(location, &stop);
        let one = Integer::one();
        let one = Rational::from_parts(&one, &one, bounds, storage).map_err(stopped)?;
        let probe = filament_exact::Quantity::new(one, unit.clone());
        let Some(base) = self.units.resolve(&probe) else {
            return Err(mismatch(missing));
        };
        let operation = match exponent {
            Some(exponent) => QuantityOperation::Power(base, exponent),
            None => QuantityOperation::Negate(base),
        };
        let evaluation =
            evaluate_quantity_unit(operation, self.exec.canonical_limits(), bounds, storage)
                .map_err(|refusal| match refusal {
                    QuantityRefusal::IllTyped(_) => ineligible(location),
                    QuantityRefusal::Identity(refusal) => SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::Identity(refusal)),
                    },
                })?;
        match evaluation {
            filament_exact::Outcome::Completed((_, unit)) => Ok(unit),
            filament_exact::Outcome::Stopped(stop) => Err(stopped(stop)),
        }
    }

    /// Unary `-` over its typed operand: integers, rationals, decimals and
    /// IEEE values.
    fn negate(
        &mut self,
        operand: NodeDraft,
        hint: Option<&ValueType>,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let (kind, value_type) = match &operand.value_type {
            ValueType::Integer | ValueType::Int(_) => {
                (NodeKind::Negate(self.push(operand)), ValueType::Integer)
            }
            ValueType::Rational(domain) => {
                let domain = match hint {
                    Some(ValueType::Rational(expected)) => expected
                        .checked_copy(self.bounds(), self.storage())
                        .map_err(|stop| self.stopped(location, &stop))?,
                    _ => domain
                        .negated(self.bounds(), self.storage())
                        .map_err(|stop| self.stopped(location, &stop))?,
                };
                let negated = domain
                    .checked_copy(self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(location, &stop))?;
                (
                    NodeKind::RationalNegate(self.push(operand), negated),
                    ValueType::Rational(domain),
                )
            }
            ValueType::Decimal(source) => {
                let (bounds, storage) = (self.bounds(), self.storage());
                let stopped = |stop| self.stopped(location, &stop);
                let target = match hint {
                    Some(ValueType::Decimal(expected)) => {
                        expected.checked_copy(bounds, storage).map_err(stopped)?
                    }
                    _ => {
                        let exact = super::exact_ops::Exact::new(bounds, storage);
                        DecimalType::from_bounds(
                            exact.neg(source.upper()).map_err(stopped)?,
                            exact.neg(source.lower()).map_err(stopped)?,
                            u64::from(source.min_scale()),
                            u64::from(source.max_scale()),
                            source.rounding(),
                            bounds,
                            storage,
                        )
                        .map_err(stopped)?
                        .map_err(|refusal| {
                            SemanticCheckRefusal::from_ill_typed(location, refusal)
                        })?
                    }
                };
                let negated = target.checked_copy(bounds, storage).map_err(stopped)?;
                (
                    NodeKind::DecimalNegate(self.push(operand), negated),
                    ValueType::Decimal(target),
                )
            }
            ValueType::Float(float) => {
                if self.scope.ieee_profile.is_none() {
                    return Err(refuse(location, CheckCause::IeeeProfileNotAdmitted));
                }
                let float = *float;
                (
                    NodeKind::Negate(self.push(operand)),
                    ValueType::Float(float),
                )
            }
            // FR-093 "Negation": a non-affine quantity keeps its own unit; the
            // type-time half of the quantity core's negate refuses an affine
            // one, as a power does.
            ValueType::Quantity(unit) => {
                let unit = unit.clone();
                self.probe_quantity_unit(&unit, None, location, location)?;
                (
                    NodeKind::QuantityNegate(self.push(operand)),
                    ValueType::Quantity(unit),
                )
            }
            // FR-093 "Negation": a bounded quantity is no operand of unary `-`.
            ValueType::BoundedQuantity(_) => return Err(ineligible(location)),
            ValueType::Boolean
            | ValueType::Text(_)
            | ValueType::Enum(_)
            | ValueType::Option(_)
            | ValueType::Composite(_)
            | ValueType::Collection(_)
            | ValueType::Map(_)
            | ValueType::Reference(_)
            | ValueType::ClockReference
            | ValueType::Population(_)
            | ValueType::Uuid
            | ValueType::String
            | ValueType::Timestamp => return Err(mismatch(&location.child(0))),
            ValueType::Bytes | ValueType::JsonObject => return Err(mismatch(&location.child(0))),
            // FR-497-AC-2: a carried quantity is no operand of unary `-`.
            ValueType::CarriedQuantity(_) => return Err(mismatch(location)),
        };
        Ok(node(kind, value_type, location))
    }

    /// Whether `x.name` over an `x` of `value_type` is a model read (FR-104,
    /// FR-363) rather than a record field read. A reference is one in a state
    /// clause, and elsewhere when `name` names a relationship end navigable
    /// from it. An `Option`, a collection or a population of references is one
    /// in a function body as in a state clause, which the hook refuses at the
    /// operand (FR-363).
    /// The owner, field and union case of `operand` when it names a guarded
    /// clock place this pass reads the presence of: `r.f` for an
    /// `Option<Clock>` field `f`, `r.f.c` for the case `c` of a union field
    /// `f` (FR-230 "Presence is derived"); `None` otherwise.
    pub(super) fn place_operand<'e>(
        &self,
        operand: fsl_forms::ExprRef<'e>,
    ) -> Option<(fsl_forms::ExprRef<'e>, String, Option<String>, usize)> {
        if self.clock_presence_places().is_empty() {
            return None;
        }
        let mut path = Vec::new();
        let mut prefixes = Vec::new();
        let mut owner = operand;
        loop {
            match owner.node() {
                fsl_forms::ExprNode::Field {
                    operand: before,
                    field,
                    ..
                } => {
                    path.push(field.clone());
                    owner = owner.at(*before);
                    prefixes.push(owner);
                }
                fsl_forms::ExprNode::Index {
                    operand: before,
                    index,
                } => {
                    let fsl_forms::ExprNode::Integer(position) = owner.at(*index).node() else {
                        return None;
                    };
                    path.push(position.to_u64()?.to_string());
                    owner = owner.at(*before);
                    prefixes.push(owner);
                }
                fsl_forms::ExprNode::SelfRef if !path.is_empty() => break,
                fsl_forms::ExprNode::Name(name)
                    if !path.is_empty()
                        && name.segments.len() == 1
                        && self.local(&name.name).is_some_and(|local| {
                            matches!(local.value_type, ValueType::Reference(_))
                        }) =>
                {
                    // A population binder is already the visited object
                    // reference. Preserve it as the presence-read owner;
                    // do not route it through the ordinary state-field
                    // lookup, where clock places have no data field.
                    break;
                }
                _ => return None,
            }
        }
        path.reverse();
        prefixes.reverse();
        let names_place = |place: &&super::timed_model::PresencePlace, path: &[String]| {
            !place.slot
                && place.path.len() == path.len()
                && place.path.iter().zip(path).all(|(step, read)| match step {
                    ClockPlaceStep::Field(name) | ClockPlaceStep::Union(name) => name == read,
                    ClockPlaceStep::Slot(_) => false,
                })
        };
        if let Some(place) = self
            .clock_presence_places()
            .iter()
            .find(|place| names_place(place, &path))
        {
            return Some((owner, place.field.clone(), place.case.clone(), path.len()));
        }
        for prefix in (1..path.len()).rev() {
            let Some(owner) = prefixes.get(prefix).copied() else {
                continue;
            };
            if let Some(place) = self
                .clock_presence_places()
                .iter()
                .find(|place| names_place(place, &path[prefix..]))
            {
                return Some((
                    owner,
                    place.field.clone(),
                    place.case.clone(),
                    path.len().saturating_sub(prefix),
                ));
            }
        }
        None
    }

    /// Whether `operand`, the operand of a field read `operand.op`, is
    /// `t.step` over a name `t` this scope does not resolve: the read is
    /// then the step label `t.step.op` of a trace variable (FR-612).
    #[ix_trace_rs::string_edge]
    pub(super) fn unbound_step_label(&self, operand: fsl_forms::ExprRef<'_>) -> bool {
        let fsl_forms::ExprNode::Field {
            operand: trace,
            field,
            ..
        } = operand.node()
        else {
            return false;
        };
        let fsl_forms::ExprNode::Name(name) = operand.at(*trace).node() else {
            return false;
        };
        field == "step"
            && self
                .name(&name.name, None, &Location::root(Origin::Expression))
                .is_err_and(|refusal| matches!(refusal.cause.as_ref(), CheckCause::MissingName(_)))
    }

    /// `comparison`, located at `location`, when it is `p = absent` or `p
    /// != absent` (either operand order) of a guarded clock place `p` this
    /// pass reads the presence of.
    pub(super) fn absent_comparison<'e>(
        &self,
        comparison: fsl_forms::ExprRef<'e>,
        location: &Location,
    ) -> Option<AbsentComparison<'e>> {
        let fsl_forms::ExprNode::Binary {
            operator,
            left,
            right,
        } = comparison.node()
        else {
            return None;
        };
        let present = match operator {
            fsl_forms::BinaryOperator::Equal => false,
            fsl_forms::BinaryOperator::NotEqual => true,
            _ => return None,
        };
        let (place, side) = match (comparison.at(*left).node(), comparison.at(*right).node()) {
            (_, fsl_forms::ExprNode::Absent) => (comparison.at(*left), 0),
            (fsl_forms::ExprNode::Absent, _) => (comparison.at(*right), 1),
            _ => return None,
        };
        let (owner, field, case, depth) = self.place_operand(place)?;
        Some(AbsentComparison {
            owner,
            owner_location: (0..depth).fold(location.child(side), |at, _| at.child(0)),
            field,
            case,
            present,
        })
    }

    /// The owner and field of `query` when it is `forall(e in r.q:
    /// present(e))` or `exists(..)`, `q` a `Sequence<Option<Clock>>` place
    /// this pass reads the presences of, with whether it is `forall`
    /// (FSpec FR-415-AC-20, STD-526 PR-03).
    pub(super) fn slot_presence_operand<'e>(
        &self,
        query: fsl_forms::ExprRef<'e>,
    ) -> Option<(fsl_forms::ExprRef<'e>, &'e str, bool)> {
        let (all, source, _) = super::timed_model::slot_presence_query(query)?;
        let source = query.at(source);
        let fsl_forms::ExprNode::Field { operand, field, .. } = source.node() else {
            return None;
        };
        self.clock_presence_places()
            .iter()
            .any(|place| place.slot && place.field == *field)
            .then(|| (source.at(*operand), field.as_str(), all))
    }

    /// `forall(e in r.q: present(e))` (`all`) or `exists(..)` over the typed
    /// owner `owner`: whether every (some) element the collection holds is
    /// present, `Boolean`. An owner that is no reference to an object type
    /// holding the place refuses `ill_typed`/`type-mismatch`.
    pub(super) fn slot_presence(
        &mut self,
        owner: NodeDraft,
        field: &str,
        all: bool,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let ValueType::Reference(object) = &owner.value_type else {
            return Err(mismatch(location));
        };
        let mut found = None;
        for place in self.clock_presence_places() {
            if place.slot
                && place.field == field
                && self.conforms_to(object, &place.owner, location)?
            {
                found = Some(place.clone());
                break;
            }
        }
        let place = found.ok_or_else(|| mismatch(location))?;
        Ok(node(
            NodeKind::SlotPresence {
                reference: self.push(owner),
                field: filament_semantic_value::declaration::FieldRef::new(
                    place.owner,
                    place.field,
                ),
                all,
            },
            ValueType::Boolean,
            location,
        ))
    }

    /// `present(r.f)` (`present(r.f.c)`) over the typed owner `owner`: the
    /// place's presence, `Boolean`. An owner of an object type holding no
    /// such place reads `r.f` as a field and `present` over it; any other
    /// owner refuses `ill_typed`/`type-mismatch` (FSpec FR-322-AC-156).
    pub(super) fn place_presence(
        &mut self,
        owner: NodeDraft,
        field: &str,
        case: Option<&str>,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let place = match &owner.value_type {
            ValueType::Reference(object) => {
                let mut found = None;
                for place in self.clock_presence_places() {
                    if !place.slot
                        && place.field == field
                        && place.case.as_deref() == case
                        && self.conforms_to(object, &place.owner, location)?
                    {
                        found = Some(place.clone());
                        break;
                    }
                }
                found
            }
            _ => None,
        };
        let Some(place) = place else {
            if case.is_some() {
                return Err(mismatch(location));
            }
            // A field of the same name that is no guarded place: `present`
            // of the field read, as the typer reads it elsewhere.
            let field_location = location.child(0);
            let read = if self.is_model_receiver(&owner.value_type, field, &field_location)? {
                self.attribute(
                    owner,
                    field,
                    None,
                    &field_location.child(0),
                    &field_location,
                    false,
                )?
            } else {
                self.field(owner, field, None, &field_location)?
            };
            if !matches!(read.value_type, ValueType::Option(_)) {
                return Err(mismatch(location));
            }
            return Ok(node(
                NodeKind::Present(self.push(read)),
                ValueType::Boolean,
                location,
            ));
        };
        Ok(node(
            NodeKind::PlacePresence {
                reference: self.push(owner),
                field: filament_semantic_value::declaration::FieldRef::new(
                    place.owner,
                    place.field,
                ),
                case: place.case,
            },
            ValueType::Boolean,
            location,
        ))
    }

    /// `ref(r.f[s]...)` over the typed owner `owner`, the `path` of fields
    /// and selectors below it and the types of the selectors (FR-230 "Clock
    /// references", "Selection"): the place id of one clock place, a
    /// `Reference<Clock>`. A name or selector that is no place of the owner
    /// refuses `ill_typed`/`type-mismatch` at the `ref`; so does a place
    /// under a `Map` value, which has no place id (FR-230-AC-62), and a
    /// selector that is no `Integer` index of a `Sequence` or `OrderedSet`,
    /// at the selector.
    ///
    /// A longer path can cross a field that is itself an object reference
    /// (`ref(self.r.x)`); the typed owner is that field's value, and the
    /// remaining path names a place of its target object.
    pub(super) fn clock_ref(
        &mut self,
        owner: NodeDraft,
        path: &[(Option<&str>, Option<Location>)],
        selectors: &[NodeDraft],
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let ValueType::Reference(object) = &owner.value_type else {
            return Err(mismatch(location));
        };
        let object = object.clone();
        let find_place = |typer: &Self,
                          object: &EffectiveId,
                          path: &[(Option<&str>, Option<Location>)]|
         -> Result<_, SemanticCheckRefusal> {
            for (place_owner, steps, node) in &typer.scope.clock_places {
                if typer.conforms_to(object, place_owner, location)? {
                    if let Some(slots) = named_by(steps, path) {
                        return Ok(Some((steps.clone(), slots, node.clone())));
                    }
                }
            }
            Ok(None)
        };
        let mut selected_owner = owner;
        let mut path_offset = 0;
        let mut place = find_place(self, &object, path)?;
        if place.is_none() && path.len() > 1 {
            // A longer path can cross an object-reference field. Read that
            // field as the owner of the remaining clock place, preserving
            // the same direct Reference<T> term the checked graph carries.
            for (index, (field, _)) in path.iter().enumerate().take(path.len() - 1) {
                let Some(field) = field else {
                    break;
                };
                let field_location = location;
                selected_owner = match &selected_owner.value_type {
                    ValueType::Reference(_) => match self.attribute(
                        selected_owner,
                        field,
                        None,
                        field_location,
                        field_location,
                        false,
                    ) {
                        Ok(value) => value,
                        Err(_) => return Err(mismatch(location)),
                    },
                    ValueType::Composite(_) => {
                        match self.field(selected_owner, field, None, field_location) {
                            Ok(value) => value,
                            Err(_) => return Err(mismatch(location)),
                        }
                    }
                    ValueType::Option(_) => return Err(mismatch(field_location)),
                    _ => break,
                };
                if let ValueType::Reference(object) = &selected_owner.value_type {
                    path_offset = index + 1;
                    place = find_place(self, object, &path[path_offset..])?;
                    if place.is_some() {
                        break;
                    }
                }
            }
        }
        let Some((steps, slots, place)) = place else {
            return Err(mismatch(location));
        };
        let Some(place) = place else {
            return Err(refuse(
                location,
                CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "S3",
                        "clock place has no emitted timed-model node",
                    ),
                ))),
            ));
        };
        let selector_offset = path[..path_offset]
            .iter()
            .filter(|(field, _)| field.is_none())
            .count();
        let clock_is_terminal_field = matches!(
            steps.last(),
            Some(ClockPlaceStep::Field(_) | ClockPlaceStep::Union(_))
        );
        let mut selected = selectors.iter().skip(selector_offset).zip(slots);
        for step in steps {
            let ClockPlaceStep::Slot(shape) = step else {
                continue;
            };
            let Some((selector, index)) = selected.next() else {
                return Err(mismatch(location));
            };
            if shape.is_map() {
                return Err(mismatch(location));
            }
            if !matches!(&selector.value_type, ValueType::Integer | ValueType::Int(_)) {
                return Err(mismatch(
                    path[path_offset + index].1.as_ref().unwrap_or(location),
                ));
            }
        }

        // Keep each selected collection element in the checked body as an
        // Index node. Facts can then prove its slot live from `size(q) > i`
        // (or refuse `unproved-presence` at the selector) while S4 unwraps
        // the same node back to its authored selector for the place-ref call.
        let mut current = self.copy_draft(&selected_owner, location)?;
        let mut checked_slots = Vec::new();
        let mut selector = selectors.iter().skip(selector_offset);
        for (index, (field, selector_location)) in path[path_offset..].iter().enumerate() {
            if clock_is_terminal_field && path_offset + index + 1 == path.len() {
                // The clock leaf (or union payload case) is represented by
                // the place template itself; it is not an ordinary model
                // attribute to type as a value read.
                continue;
            }
            if let Some(field) = field {
                let owner = self.copy_draft(&current, location)?;
                current = if let Some(collection) =
                    self.clock_collection_field(owner, field, location)?
                {
                    collection
                } else {
                    match &current.value_type {
                        ValueType::Reference(_) => {
                            self.attribute(current, field, None, location, location, false)?
                        }
                        ValueType::Composite(_) => self.field(current, field, None, location)?,
                        _ => return Err(mismatch(location)),
                    }
                };
                continue;
            }
            let Some(index) = selector.next() else {
                return Err(mismatch(location));
            };
            let (kind, value_type) = match &current.value_type {
                ValueType::Collection(collection) => {
                    let kind = match collection.kind() {
                        filament_exact::CollectionKind::Sequence => {
                            filament_checked::node::IndexedKind::Sequence
                        }
                        filament_exact::CollectionKind::OrderedSet => {
                            filament_checked::node::IndexedKind::OrderedSet
                        }
                        _ => return Err(mismatch(selector_location.as_ref().unwrap_or(location))),
                    };
                    (kind, self.copy_type(collection.element(), location)?)
                }
                _ => return Err(mismatch(selector_location.as_ref().unwrap_or(location))),
            };
            let selector_location = selector_location.as_ref().unwrap_or(location);
            let checked = node(
                NodeKind::Index {
                    collection: self.push(current),
                    index: {
                        let index = self.copy_draft(index, location)?;
                        self.push(index)
                    },
                    kind,
                },
                value_type,
                selector_location,
            );
            let slot = self.copy_draft(&checked, selector_location)?;
            checked_slots.push(self.push(slot));
            current = checked;
        }
        let reference = self.push(selected_owner);
        Ok(node(
            NodeKind::PlaceReference {
                reference,
                place: place.clone(),
                slots: checked_slots,
            },
            crate::model::clock_reference::clock_reference_type(),
            location,
        ))
    }

    /// A clock collection is a place, not an ordinary model attribute. Keep
    /// a typed field-shaped path under an Index so FR-1040's interval proof
    /// can compare `size(self.q)` with `self.q[i]`. PlaceReference lowering
    /// emits only the selector, so this synthetic field never becomes a
    /// package value read.
    #[implements("FSpec-FR-772-AC-4")]
    fn clock_collection_field(
        &mut self,
        owner: NodeDraft,
        field: &str,
        location: &Location,
    ) -> Result<Option<NodeDraft>, SemanticCheckRefusal> {
        let ValueType::Reference(object) = &owner.value_type else {
            return Ok(None);
        };
        let mut found = None;
        for (candidate, path, key) in &self.scope.clock_places {
            if !self.conforms_to(object, candidate, location)? {
                continue;
            }
            if let ([ClockPlaceStep::Field(name), ClockPlaceStep::Slot(shape)], Some(key)) =
                (path.as_slice(), key)
            {
                if name == field {
                    found = Some((*shape, key.clone()));
                    break;
                }
            }
        }
        let Some((shape, place_key)) = found else {
            return Ok(None);
        };
        let kind = match (shape.ordered(), shape.unique(), shape.is_map()) {
            (true, false, false) => CollectionKind::Sequence,
            (true, true, false) => CollectionKind::OrderedSet,
            (false, true, false) | (_, _, true) => CollectionKind::Set,
            (false, false, false) => return Ok(None),
        };
        let cardinality = shape
            .max()
            .map(|maximum| bound(shape.min(), maximum, location))
            .transpose()?;
        let value_type = ValueType::collection(
            CollectionType::new(
                kind,
                crate::model::clock_reference::clock_reference_type(),
                cardinality,
            ),
            self.bounds(),
            self.storage(),
        )
        .map_err(|stop| self.stopped(location, &stop))?;
        Ok(Some(node(
            NodeKind::Field {
                operand: self.push(owner),
                field: filament_checked::node::RecordField::new(place_key, field),
                optional: false,
            },
            value_type,
            location,
        )))
    }

    /// A collection-typed `PlaceReference` is the slot domain of its place and
    /// is built only here; every other `PlaceReference` is a `ref(..)` that
    /// [`Self::clock_ref`] types `Reference<Clock>`. Lowering tells them apart
    /// by that type.
    ///
    /// The clock collection `field` of the record element `operand` selects
    /// (FR-230-AC-67): `operand` is read from an object reference through
    /// fields and selectors, and the steps with `field` and its slot name a
    /// clock place of the unit. The node is typed as the collection of clock
    /// references, as [`Self::clock_collection_field`] types an object's own.
    #[implements("FR-230-AC-67")]
    fn record_clock_collection(
        &mut self,
        operand: &NodeDraft,
        field: &str,
        location: &Location,
    ) -> Result<Option<NodeDraft>, SemanticCheckRefusal> {
        use ClockPlaceStep;
        let mut names: Vec<Option<String>> = vec![None, Some(field.to_owned())];
        // The selector nodes, innermost first while walking; `None` is the
        // operand itself, which is pushed only once the place is found.
        let mut slot_nodes: Vec<Option<NodeId>> = Vec::new();
        let mut current: Option<NodeId> = None;
        let (owner_id, object) = loop {
            let node = match current {
                None => operand,
                Some(id) => match self.body.get(id) {
                    Some(node) => node,
                    None => return Ok(None),
                },
            };
            let (next, name) = match &node.kind {
                NodeKind::Index { collection, .. } => {
                    slot_nodes.push(current);
                    (*collection, None)
                }
                NodeKind::Field {
                    operand,
                    field: record_field,
                    ..
                } => (*operand, Some(record_field.name().to_owned())),
                NodeKind::Attribute {
                    reference, field, ..
                } => (*reference, Some(field.name.clone())),
                _ => return Ok(None),
            };
            names.push(name);
            current = Some(next);
            let Some(next_node) = self.body.get(next) else {
                return Ok(None);
            };
            if let ValueType::Reference(object) = &next_node.value_type {
                break (next, object.clone());
            }
        };
        names.reverse();
        slot_nodes.reverse();
        let mut found = None;
        for (owner, steps, key) in &self.scope.clock_places {
            let named = steps.len() == names.len()
                && steps
                    .iter()
                    .zip(&names)
                    .all(|(step, name)| match (step, name) {
                        (ClockPlaceStep::Field(step), Some(name)) => step == name,
                        (ClockPlaceStep::Slot(_), None) => true,
                        _ => false,
                    });
            if !named || !self.conforms_to(&object, owner, location)? {
                continue;
            }
            found = match (steps.last(), key) {
                (Some(ClockPlaceStep::Slot(shape)), Some(key)) if !shape.is_map() => {
                    Some((*shape, key.clone()))
                }
                _ => None,
            };
            if found.is_some() {
                break;
            }
        }
        let Some((shape, place_key)) = found else {
            return Ok(None);
        };
        // The slot domain of the collection (FSpec FR-772): the selectors of
        // its live slots, `Set<Integer>` bounded by the collection's maximum.
        // Its slot terms are the selectors of the slot steps before the last.
        let operand = self.copy_draft(operand, location)?;
        let operand_id = self.push(operand);
        let slot_nodes = slot_nodes
            .into_iter()
            .map(|slot| slot.unwrap_or(operand_id))
            .collect();
        let cardinality = shape.max().map(CardinalityBound::at_most);
        let value_type = ValueType::collection(
            CollectionType::new(CollectionKind::Set, ValueType::Integer, cardinality),
            self.bounds(),
            self.storage(),
        )
        .map_err(|stop| self.stopped(location, &stop))?;
        Ok(Some(node(
            NodeKind::PlaceReference {
                reference: owner_id,
                place: place_key,
                slots: slot_nodes,
            },
            value_type,
            location,
        )))
    }

    /// Whether a `value_type` receiver can be a model receiver of `name`, its
    /// relationship lookup's stop refused at `location`.
    pub(crate) fn is_model_receiver(
        &self,
        value_type: &ValueType,
        name: &str,
        location: &Location,
    ) -> Result<bool, SemanticCheckRefusal> {
        Ok(match value_type {
            ValueType::Reference(object) => {
                self.in_state_clause()
                    || self.model_family
                    || !self
                        .scope
                        .relationships()
                        .navigable(
                            &self.scope.types,
                            object.clone(),
                            name,
                            super::exact_ops::Exact::new(self.bounds(), self.storage()),
                        )
                        .map_err(|stop| self.stopped(location, &stop))?
                        .is_empty()
            }
            ValueType::Option(element) => Self::holds_references(element),
            ValueType::Collection(collection) => Self::holds_references(collection.element()),
            ValueType::Map(map) => Self::holds_references(map.values()),
            ValueType::Population(_) => true,
            ValueType::Boolean
            | ValueType::Int(_)
            | ValueType::Integer
            | ValueType::Text(_)
            | ValueType::String
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::Enum(_)
            | ValueType::Composite(_)
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_) => false,
            // A clock-place reference names a place, not an object: it is
            // never a model receiver (FR-230-AC-71).
            ValueType::ClockReference => false,
            ValueType::Bytes | ValueType::JsonObject => false,
        })
    }

    /// Whether `value_type` is, or holds through an option, a collection or a
    /// map's values, a reference. The descent is a loop, so a type nested to
    /// any depth the parser admits does not consume the thread's stack.
    fn holds_references(value_type: &ValueType) -> bool {
        let mut current = value_type;
        loop {
            current = match current {
                ValueType::Reference(_) => return true,
                ValueType::Option(element) => element,
                ValueType::Collection(collection) => collection.element(),
                ValueType::Map(map) => map.values(),
                ValueType::Boolean
                | ValueType::Int(_)
                | ValueType::Integer
                | ValueType::Text(_)
                | ValueType::String
                | ValueType::Uuid
                | ValueType::Timestamp
                | ValueType::Enum(_)
                | ValueType::Composite(_)
                | ValueType::Rational(_)
                | ValueType::Decimal(_)
                | ValueType::Float(_)
                | ValueType::Quantity(_)
                | ValueType::BoundedQuantity(_)
                | ValueType::CarriedQuantity(_)
                | ValueType::Population(_)
                | ValueType::ClockReference
                | ValueType::Bytes
                | ValueType::JsonObject => return false,
            };
        }
    }

    /// `deref(r).f` over the typed reference `r`, read at
    /// `operand_location` (the `deref(r)` operand's own location), or the
    /// navigation `r.name` over one of its relationship ends (FR-363).
    /// `derefed` is whether the source wrote an explicit `deref(...)`
    /// (`self.f`/`r.f` inside a state clause never does; SR-750 FND-008
    /// round 2).
    fn attribute(
        &mut self,
        reference: NodeDraft,
        field: &str,
        member_span: Option<Span>,
        operand_location: &Location,
        location: &Location,
        derefed: bool,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        if let ValueType::Reference(object) = &reference.value_type {
            let mut found = None;
            for history in self.history {
                if history.name == field
                    && self.conforms_to(object, &history.object_type, location)?
                {
                    found = Some(history);
                    break;
                }
            }
            if let Some(history) = found {
                let object_type = history.object_type.clone();
                let value_type = self.copy_type(&history.value_type, location)?;
                return Ok(node(
                    NodeKind::History {
                        reference: self.push(reference),
                        object_type,
                        field: field.to_owned(),
                    },
                    value_type,
                    location,
                ));
            }
        }
        let field_reads = derefed || self.in_state_clause() || self.model_family;
        let value_type = self.copy_type(&reference.value_type, location)?;
        let on_self = self.state.as_ref().is_some_and(
            |state| matches!(&reference.kind, NodeKind::Local(slot) if *slot == state.self_slot),
        );
        let query_receiver = member_span.and_then(|_| self.capture_model_receiver(&value_type));
        let reference = self.push(reference);
        let mut attribute = self.model_node(
            super::state_model::Form::Attribute {
                reference,
                value_type,
                field: field.to_owned(),
                member_span,
                operand_location: operand_location.clone(),
                derefed,
                field_reads,
            },
            location,
        )?;
        // A field the writing operation narrows reads through its
        // immediate parent's declared type and presence.
        if on_self {
            if let NodeKind::Attribute {
                field, optional, ..
            } = &mut attribute.kind
            {
                let projected = self
                    .state
                    .as_ref()
                    .and_then(|state| state.parent_projections.get(&*field));
                if let Some((declared, presence)) = projected {
                    *optional = *presence == Presence::Optional;
                    let declared = self.copy_type(declared, location)?;
                    attribute.value_type = if *optional {
                        ValueType::option(declared, self.bounds(), self.storage())
                            .map_err(|stop| self.stopped(location, &stop))?
                    } else {
                        declared
                    };
                }
            }
        }
        if let (Some(span), Some(receiver)) = (member_span, query_receiver) {
            self.observe_model_member(span, &receiver, reference, &attribute, derefed, field_reads);
        }
        Ok(attribute)
    }

    /// `self` (FR-104): in a state clause, the context object,
    /// `Reference<M::T>`. Outside a state clause no declaration binds it, so
    /// it refuses `missing_declaration`/`missing-name`.
    fn self_reference(&self, location: &Location) -> Result<NodeDraft, SemanticCheckRefusal> {
        let Some(state) = &self.state else {
            return Err(refuse(location, CheckCause::MissingSelf));
        };
        self.bound_slot(state.self_slot, location)
    }

    /// `result` (FR-104): admitted only in a postcondition of an operation
    /// that declares a result, typed as that result. Anywhere else it
    /// refuses `wrong_snapshot`/`wrong-anchor`, naming the clause kind and
    /// the operation.
    fn operation_result(&self, location: &Location) -> Result<NodeDraft, SemanticCheckRefusal> {
        match &self.state {
            Some(StateContext {
                result_slot: Some(slot),
                ..
            }) => self.bound_slot(*slot, location),
            state => Err(refuse(
                location,
                CheckCause::UnanchoredResult {
                    clause: state.as_ref().map(|state| state.kind),
                    operation: state.as_ref().and_then(|state| state.operation.clone()),
                },
            )),
        }
    }

    /// A read of `slot`, a state clause's own `self` or `result` binding,
    /// bound for the whole clause before its body is typed.
    fn bound_slot(
        &self,
        slot: Slot,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        // Locals are pushed in slot order, so they are sorted by slot.
        let local = self
            .locals
            .binary_search_by_key(&slot, |local| local.slot)
            .ok()
            .and_then(|index| self.locals.get(index))
            .ok_or_else(|| mismatch(location))?;
        Ok(node(
            NodeKind::Local(slot),
            self.copy_type(&local.value_type, location)?,
            location,
        ))
    }

    /// `reaches(source, target, edge)` over the typed `source` and `target`
    /// (FR-104): for a complete model, each endpoint conforms to the
    /// inherited edge's declaring type `T`, and the edge targets
    /// `Reference<T>`. An absent model retains exact `Reference<T>` endpoint
    /// typing. Anything else,
    /// a set, bag or ordered set of references included, refuses
    /// `ill_typed`/`operator-ineligible` at the `reaches`.
    fn reaches(
        &mut self,
        source: NodeDraft,
        target: NodeDraft,
        edge: &str,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let source_type = self.copy_type(&source.value_type, location)?;
        let target_type = self.copy_type(&target.value_type, location)?;
        let source = self.push(source);
        let target = self.push(target);
        self.model_node(
            super::state_model::Form::Reaches {
                source,
                source_type,
                target,
                target_type,
                edge: edge.to_owned(),
            },
            location,
        )
    }

    /// Whether a state clause's `pre(e)` operand contains, in its own
    /// syntax, an eligible state read (FR-104 "Observations of reads"):
    /// `self`, a field read through `self` or through a reference-typed
    /// operation parameter, `allInstances`, `lookup` or a nested `pre`. A
    /// field read through a `let` or binder name is never one: a name bound
    /// outside the `pre` is a capture (FSpec's `let s = self in
    /// pre(s.version)` row), and one bound inside it names no parameter.
    /// Parameters, literals and `result` alone are never eligible (FSpec:
    /// "a bare or parameter-only historical selection refuses").
    fn state_pre_eligible(&self, operand: ExprRef<'_>) -> bool {
        let mut inner: BTreeSet<&str> = BTreeSet::new();
        let mut pending = vec![operand];
        while let Some(expression) = pending.pop() {
            match expression.node() {
                ExprNode::Let { name, .. } => {
                    inner.insert(name);
                }
                ExprNode::Query { binder, .. }
                | ExprNode::Count { binder, .. }
                | ExprNode::Sum { binder, .. } => {
                    inner.insert(binder);
                }
                ExprNode::Accumulate {
                    accumulator,
                    binder,
                    ..
                } => {
                    inner.insert(accumulator);
                    inner.insert(binder);
                }
                _ => {}
            }
            pending.extend(expression.children());
        }
        let parameter = |name: &str| {
            !inner.contains(name)
                && self
                    .local(name)
                    .is_some_and(|local| local.kind == LocalKind::Parameter)
        };
        let mut pending = vec![operand];
        while let Some(expression) = pending.pop() {
            match expression.node() {
                ExprNode::SelfRef
                | ExprNode::AllInstances { .. }
                | ExprNode::Lookup { .. }
                | ExprNode::Pre(_) => return true,
                ExprNode::Field {
                    operand: reference, ..
                }
                | ExprNode::Deref(reference)
                    if reference_root(expression.at(*reference)).is_some_and(parameter) =>
                {
                    return true;
                }
                _ => {}
            }
            pending.extend(expression.children());
        }
        false
    }

    /// `e.f` over a typed record or a Delivery identity.
    #[implements("FR-230-AC-67")]
    #[ix_trace_rs::string_edge]
    #[implements("FSpec-FR-828-AC-1", "FSpec-FR-828-AC-9", "FSpec-FR-322-AC-482")]
    fn field(
        &mut self,
        operand: NodeDraft,
        field: &str,
        member_span: Option<Span>,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        if matches!(operand.value_type, ValueType::Bytes | ValueType::JsonObject) {
            return Err(ineligible(location));
        }
        let ValueType::Composite(key) = &operand.value_type else {
            return Err(mismatch(location));
        };
        if let Some(kind) = super::step_read::identity_of_key(key) {
            use filament_checked::node::StepIdentityMember;
            if kind != filament_checked::node::StepIdentityField::Delivery {
                return Err(ineligible(location));
            }
            let (member, value_type) = match field {
                "index" => (StepIdentityMember::Index, ValueType::Integer),
                "message" => (
                    StepIdentityMember::Message,
                    super::step_read::identity_value_type(
                        filament_checked::node::StepIdentityField::Message,
                        key.package(),
                        self.bounds(),
                        self.storage(),
                    )
                    .map_err(|stop| self.stopped(location, &stop))?,
                ),
                _ => return Err(ineligible(location)),
            };
            return Ok(node(
                NodeKind::StepIdentityProject {
                    operand: self.push(operand),
                    member,
                },
                value_type,
                location,
            ));
        }
        let declaration = self
            .scope
            .types
            .composite(key, self.bounds(), self.storage())
            .map_err(|stop| self.stopped(location, &stop))?;
        let Some(declaration) = declaration else {
            return Err(mismatch(location));
        };
        let CompositeShape::Record(fields) = declaration.shape() else {
            return Err(mismatch(location));
        };
        let Some(declared) = fields.iter().find(|declared| declared.name() == field) else {
            // A record's clock fields are places, not data (FR-230 "Records,
            // tuples and unions"): `size(self.ts[0].ys)` reads the size of
            // the clock collection the selected element holds (FR-230-AC-67).
            if let Some(collection) = self.record_clock_collection(&operand, field, location)? {
                return Ok(collection);
            }
            self.observe_missing_record_field(member_span);
            return Err(refuse(
                location,
                if key.package() == super::plan_value::PLAN_PACKAGE {
                    CheckCause::PlanUnknownField {
                        owner: declaration.name().into(),
                        field: field.into(),
                        span: member_span,
                    }
                } else {
                    CheckCause::UnknownField {
                        owner: declaration.name().into(),
                        field: field.into(),
                        span: member_span,
                    }
                },
            ));
        };
        let optional = declared.presence() == Presence::Optional;
        let declared_type = self.copy_type(declared.value_type(), location)?;
        let value_type = if optional {
            ValueType::option(declared_type, self.bounds(), self.storage())
                .map_err(|stop| self.stopped(location, &stop))?
        } else {
            declared_type
        };
        let field = RecordField::new(key.clone(), field);
        self.observe_record_field(member_span, &field, fields);
        Ok(node(
            NodeKind::Field {
                operand: self.push(operand),
                field,
                optional,
            },
            value_type,
            location,
        ))
    }

    /// `receiver.member(args)` (FR-151, `filament.model.dispatch.single/v1`):
    /// whether a dispatch call checks in this clause at all. It checks only
    /// inside an invariant, precondition or postcondition (TC-196 D07).
    fn dispatch_admitted(&mut self, location: &Location) -> Result<(), SemanticCheckRefusal> {
        self.model_check(
            super::state_model::Form::DispatchContext(self.clause_kind),
            location,
        )
        .map(|_| ())
    }

    /// The dispatch-eligible operation `member` a call with `arity`
    /// arguments names on its typed receiver: the receiver is `self`, a
    /// `deref(...)` result or another `Reference<T>` value, and `member`
    /// resolves statically against `T`'s exposed dispatch-eligible
    /// operations. Returns the operation's index and declaration.
    fn dispatch_operation(
        &mut self,
        receiver: &NodeDraft,
        member: &str,
        arity: usize,
        location: &Location,
    ) -> Result<(usize, &'a DispatchOperation), SemanticCheckRefusal> {
        let index = match self.model_check(
            super::state_model::Form::DispatchOperation {
                receiver_type: self.copy_type(&receiver.value_type, location)?,
                member: member.to_owned(),
                arity,
            },
            location,
        )? {
            super::state_model::Checked::Operation(index) => index,
            _ => return Err(super::state_model::fault(location)),
        };
        self.scope
            .dispatch_operations
            .get(index)
            .map(|operation| (index, operation))
            .ok_or_else(|| super::state_model::fault(location))
    }

    /// A dispatch call argument typed against its declared parameter type
    /// (`filament.model.dispatch.single/v1`: "its arguments are type-checked
    /// statically against `o`'s signature with reference upcasts only").
    /// Unlike a checked operand, this never calls [`coerce`]: an ordinary
    /// call admits an `Integer`/`Int[..]` argument into a wider or
    /// differently-bounded `Int[..]` parameter, which a dispatch call must
    /// not. A `Reference<T>` argument is admitted where `T` exactly matches
    /// the declared parameter (reflexive), or where `T` is a proper subtype
    /// of it in `self.scope.types`'s own admitted generalization graph (H1,
    /// #204 round 1) -- the static upcast case FR-151 names, never a wider
    /// admission than the spec allows. The upcast changes only this node's
    /// own static/declared type at the binding site; the runtime
    /// `ObjectReference` triple underneath is untouched. A conditional or
    /// `let` passes the parameter type into its branches or body, so only
    /// the value an argument's branches yield reaches this.
    fn upcast(
        &mut self,
        typed: NodeDraft,
        required: &ValueType,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let upcast_type = self.model_type(
            super::state_model::Form::Argument {
                actual: self.copy_type(&typed.value_type, location)?,
                required: self.copy_type(required, location)?,
            },
            location,
        )?;
        if matches!(typed.value_type, ValueType::Integer | ValueType::Int(_))
            && matches!(
                typed.kind,
                NodeKind::IntegerDivision { .. } | NodeKind::Local(_)
            )
        {
            if let ValueType::Int(target) = required {
                let target = target
                    .checked_copy(self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(location, &stop))?;
                let value_type = self.copy_type(required, location)?;
                let location = typed.location.clone();
                return Ok(NodeDraft {
                    kind: NodeKind::Coerce(self.push(typed), target),
                    value_type,
                    location,
                    equality_producer: None,
                    field_population: None,
                    equality_range_context: None,
                    type_argument: None,
                    binder_annotation: None,
                });
            }
            return Ok(typed);
        }
        let mut typed = typed;
        typed.value_type = upcast_type;
        Ok(typed)
    }

    /// The record declaration `name` a record literal builds, and its
    /// declared fields.
    fn record_declaration(
        &self,
        name: &str,
        location: &Location,
    ) -> Result<(filament_exact::NodeKey, &'a [FieldDeclaration]), SemanticCheckRefusal> {
        let scope: &'a Scope = self.scope;
        let value_type = self.type_named(name, location)?;
        let ValueType::Composite(key) = &value_type else {
            return Err(mismatch(location));
        };
        let key = key.clone();
        let declaration = scope
            .types
            .composite(&key, self.bounds(), self.storage())
            .map_err(|stop| self.stopped(location, &stop))?;
        let Some(CompositeShape::Record(declared)) =
            declaration.map(filament_semantic_value::declaration::CompositeDeclaration::shape)
        else {
            return Err(mismatch(location));
        };
        Ok((key, declared))
    }

    /// Admit a record literal's initializer of `field` at `field_location`
    /// into `supplied`: a `null` is admitted now; a value expression names
    /// the slot it fills and the type it is checked against once typed.
    #[allow(clippy::type_complexity)]
    fn record_field<'d>(
        declared: &'d [FieldDeclaration],
        supplied: &mut [Option<RecordSlot<NodeId>>],
        field: &str,
        initializer: FieldInitializer,
        field_location: &Location,
    ) -> Result<(usize, Option<(&'d ValueType, ExprId)>), SemanticCheckRefusal> {
        let (index, declaration) = declared
            .iter()
            .enumerate()
            .find(|(_, declaration)| declaration.name() == field)
            .ok_or_else(|| mismatch(field_location))?;
        let slot = supplied
            .get_mut(index)
            .ok_or_else(|| mismatch(field_location))?;
        if slot.is_some() {
            return Err(mismatch(field_location));
        }
        let optional = declaration.presence() == Presence::Optional;
        match initializer {
            FieldInitializer::Null if optional => {
                *slot = Some(RecordSlot::<NodeId>::Null);
                Ok((index, None))
            }
            FieldInitializer::Null => Err(mismatch(field_location)),
            FieldInitializer::Value(expression) => {
                Ok((index, Some((declaration.value_type(), expression))))
            }
        }
    }

    /// A record literal's node over every field it supplied: an optional
    /// field it left out is absent, a required one refuses.
    fn record(
        key: filament_exact::NodeKey,
        declared: &[FieldDeclaration],
        supplied: Vec<Option<RecordSlot<NodeId>>>,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let mut slots = Vec::with_capacity(declared.len());
        for (declaration, slot) in declared.iter().zip(supplied) {
            slots.push(match slot {
                Some(slot) => slot,
                None if declaration.presence() == Presence::Optional => {
                    RecordSlot::<NodeId>::Absent
                }
                None => return Err(mismatch(location)),
            });
        }
        Ok(node(
            NodeKind::Record {
                declaration: key.clone(),
                slots,
            },
            ValueType::Composite(key),
            location,
        ))
    }

    /// The collection type a `kind` literal takes: its unique expected
    /// collection type.
    fn collection_type(
        &self,
        kind: CollectionKind,
        hint: Option<&ValueType>,
        location: &Location,
    ) -> Result<CollectionType, SemanticCheckRefusal> {
        match hint {
            None => Err(SemanticCheckRefusal::ill_typed(
                location,
                IllTypedCause::AmbiguousLiteral,
            )),
            Some(ValueType::Collection(collection_type)) if collection_type.kind() == kind => {
                collection_type
                    .checked_copy(self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(location, &stop))
            }
            Some(_) => Err(mismatch(location)),
        }
    }

    /// The map type a literal takes: its unique expected map type.
    #[implements("FSpec-FR-144-AC-35", "FSpec-FR-322-AC-659")]
    fn map_type(
        &self,
        hint: Option<&ValueType>,
        location: &Location,
    ) -> Result<MapType, SemanticCheckRefusal> {
        match hint {
            None => Err(SemanticCheckRefusal::ill_typed(
                location,
                IllTypedCause::AmbiguousLiteral,
            )),
            Some(ValueType::Map(map_type)) => map_type
                .checked_copy(self.bounds(), self.storage())
                .map_err(|stop| self.stopped(location, &stop)),
            Some(_) => Err(mismatch(location)),
        }
    }

    /// A declared conversion or query target, resolved and checked.
    fn declared_target(
        &self,
        target: &fsl_forms::TypeForm,
        location: &Location,
    ) -> Result<ValueType, SemanticCheckRefusal> {
        let target = self.resolve_type(target, location)?;
        self.check_declared_type(&target, location)?;
        Ok(target)
    }

    /// FR-150: the `identity-observing-form` refusal of the `node` form at
    /// `location` when `operand` is, or contains, a reference into a
    /// `symmetric` population; `None` otherwise.
    fn identity_observing(
        &self,
        location: &Location,
        node: IdentityNode,
        form: IdentityForm,
        operand: &ValueType,
    ) -> Option<SemanticCheckRefusal> {
        // FR-150 applies to checked clauses and refinement rows. Function
        // bodies are type-checked with the same model scope, but their rules
        // are deliberately unaffected by a population annotation (FR-150-AC-7).
        if self.clause_kind == ClauseKind::Body {
            return None;
        }
        let population =
            match self
                .scope
                .symmetric_population_in(operand, self.bounds(), self.storage())
            {
                Ok(Some(population)) => population.clone(),
                Ok(None) => return None,
                Err(stop) => return Some(self.stopped(location, &stop)),
            };
        Some(refuse(
            location,
            CheckCause::IdentityObservingForm(Box::new(IdentityObserving {
                node,
                form,
                population,
            })),
        ))
    }

    /// `convert<target>(e)` over the typed operand `e`.
    fn convert(
        &mut self,
        target: &ValueType,
        operand: NodeDraft,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        if &operand.value_type == target
            && matches!(&operand.value_type, ValueType::Text(_) | ValueType::String)
        {
            return Ok(operand);
        }
        match (&operand.value_type, target) {
            (ValueType::Text(_) | ValueType::String, target)
                if matches!(
                    target,
                    ValueType::Integer
                        | ValueType::Int(_)
                        | ValueType::Decimal(_)
                        | ValueType::Rational(_)
                        | ValueType::Float(_)
                        | ValueType::Quantity(_)
                ) =>
            {
                let converted = self.copy_type(target, location)?;
                let value_type = self.copy_type(target, location)?;
                Ok(node(
                    NodeKind::ConvertText(converted, self.push(operand)),
                    value_type,
                    location,
                ))
            }
            (ValueType::Text(_) | ValueType::String, _) => Err(ineligible(location)),
            (ValueType::Collection(source), ValueType::Collection(to)) => {
                if source.element() != to.element() {
                    return Err(mismatch(location));
                }
                // A Set or Bag read as an ordered collection is read in the
                // identity-sorted order of its elements.
                if !source.kind().is_ordered() && to.kind().is_ordered() {
                    if let Some(refusal) = self.identity_observing(
                        location,
                        IdentityNode::Convert,
                        IdentityForm::OrderSensitiveTraversal,
                        &operand.value_type,
                    ) {
                        return Err(refusal);
                    }
                }
                let converted = to
                    .checked_copy(self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(location, &stop))?;
                let value_type = self.copy_type(target, location)?;
                Ok(node(
                    NodeKind::ConvertCollection {
                        target: converted,
                        operand: self.push(operand),
                    },
                    value_type,
                    location,
                ))
            }
            (ValueType::Collection(_), _) | (_, ValueType::Collection(_)) => {
                Err(mismatch(location))
            }
            (ValueType::Float(_), ValueType::Rational(domain)) => {
                if self.scope.ieee_profile.is_none() {
                    return Err(refuse(location, CheckCause::IeeeProfileNotAdmitted));
                }
                let domain = domain
                    .checked_copy(self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(location, &stop))?;
                let value_type = self.copy_type(target, location)?;
                Ok(node(
                    NodeKind::IeeeToRational(self.push(operand), domain),
                    value_type,
                    location,
                ))
            }
            // FR-397 "Conversion into a float": a float of the target's width
            // whose mode differs is the operand retyped. The mode is part of
            // the type; no node is built, nothing is charged.
            (ValueType::Float(source), ValueType::Float(to)) if source.width() == to.width() => {
                let mut retyped = operand;
                retyped.value_type = self.copy_type(target, location)?;
                Ok(retyped)
            }
            // A cross-width float, or an `Integer`, `Int[..]`, `Rational[..]`
            // or `Decimal[..]`, converts through the owned IEEE operation.
            (
                ValueType::Float(_)
                | ValueType::Integer
                | ValueType::Int(_)
                | ValueType::Rational(_)
                | ValueType::Decimal(_),
                ValueType::Float(_),
            ) => {
                if self.scope.ieee_profile.is_none() {
                    return Err(refuse(location, CheckCause::IeeeProfileNotAdmitted));
                }
                let converted = self.converted(&operand.value_type, target, location)?;
                let value_type = self.copy_type(target, location)?;
                Ok(node(
                    NodeKind::ConvertScalar(converted, self.push(operand)),
                    value_type,
                    location,
                ))
            }
            (
                ValueType::Integer
                | ValueType::Int(_)
                | ValueType::Rational(_)
                | ValueType::Decimal(_),
                ValueType::Integer
                | ValueType::Int(_)
                | ValueType::Rational(_)
                | ValueType::Decimal(_),
            ) => {
                use super::numeric_conversion::{classify, Class};
                let class = classify(
                    &operand.value_type,
                    target,
                    super::exact_ops::Exact::new(self.bounds(), self.storage()),
                )
                .map_err(|stop| self.stopped(location, &stop))?
                .ok_or_else(|| {
                    SemanticCheckRefusal::ill_typed(location, IllTypedCause::OperatorIneligible)
                })?;
                let kind =
                    if let (Class::ScaleReduction, ValueType::Decimal(decimal)) = (class, target) {
                        let decimal = decimal
                            .checked_copy(self.bounds(), self.storage())
                            .map_err(|stop| self.stopped(location, &stop))?;
                        NodeKind::ConvertDecimal(self.push(operand), decimal)
                    } else {
                        let converted = self.converted(&operand.value_type, target, location)?;
                        NodeKind::ConvertScalar(converted, self.push(operand))
                    };
                Ok(node(kind, self.copy_type(target, location)?, location))
            }
            (
                ValueType::Quantity(_) | ValueType::CarriedQuantity(_),
                ValueType::Quantity(_) | ValueType::CarriedQuantity(_),
            )
            | (
                ValueType::BoundedQuantity(_),
                ValueType::Quantity(_) | ValueType::BoundedQuantity(_),
            )
            | (ValueType::Quantity(_), ValueType::BoundedQuantity(_)) => {
                let Some(source_unit) = quantity_unit(&operand.value_type) else {
                    return Err(mismatch(location));
                };
                let Some(target_unit) = quantity_unit(target) else {
                    return Err(mismatch(location));
                };
                let compatible = match self
                    .units
                    .get(source_unit.clone())
                    .zip(self.units.get(target_unit.clone()))
                {
                    Some((source, target)) => source
                        .converts_to(target, self.bounds(), self.storage())
                        .map_err(|stop| self.stopped(location, &stop))?,
                    None => false,
                };
                if !compatible {
                    return Err(mismatch(location));
                }
                let converted = self.converted(&operand.value_type, target, location)?;
                let value_type = self.copy_type(target, location)?;
                Ok(node(
                    NodeKind::ConvertScalar(converted, self.push(operand)),
                    value_type,
                    location,
                ))
            }
            (source, _) => {
                if matches!(source, ValueType::Float(_))
                    || !admits_equality_conversion(
                        source,
                        target,
                        &self.units,
                        self.bounds(),
                        self.storage(),
                    )
                    .map_err(|stop| self.stopped(location, &stop))?
                {
                    return Err(self
                        .identity_observing(
                            location,
                            IdentityNode::Convert,
                            IdentityForm::ReferenceConversion,
                            source,
                        )
                        .unwrap_or_else(|| mismatch(location)));
                }
                let converted = self.converted(source, target, location)?;
                let value_type = self.copy_type(target, location)?;
                Ok(node(
                    NodeKind::ConvertScalar(converted, self.push(operand)),
                    value_type,
                    location,
                ))
            }
        }
    }

    /// The operand `convert<target>(e)` for `e` of static type `source`,
    /// both types copied under this pass's bounds and storage.
    fn converted(
        &self,
        source: &ValueType,
        target: &ValueType,
        location: &Location,
    ) -> Result<StorageBox<EqualityOperand>, SemanticCheckRefusal> {
        let operand = EqualityOperand::converted(
            self.copy_type(source, location)?,
            self.copy_type(target, location)?,
        );
        StorageBox::admitted(operand, self.bounds(), self.storage())
            .map_err(|stop| self.stopped(location, &stop))
    }

    /// The queried type `T` of `allInstances<T>(p)` or `lookup<T>(p, r)`
    /// (FR-153), resolved and checked: an object reference type.
    fn population_target(
        &mut self,
        target: &fsl_forms::TypeForm,
        location: &Location,
    ) -> Result<ValueType, SemanticCheckRefusal> {
        self.model_type(super::state_model::Form::Target(target.clone()), location)
    }

    /// `allInstances<T>(p)` (FR-153) over the typed population `p`: `p`'s
    /// own checked `Population<T>[N]` type (`ValueType::Population`) gives
    /// the result's declared bound `[0,N]` directly; no runtime value is
    /// consulted at check time.
    fn all_instances(
        &mut self,
        target: &ValueType,
        population: NodeDraft,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let population_type = self.copy_type(&population.value_type, location)?;
        let target = self.copy_type(target, location)?;
        let operand_location = population.location.clone();
        let population = self.push(population);
        self.model_node(
            super::state_model::Form::AllInstances {
                target,
                population,
                population_type,
                operand_location,
            },
            location,
        )
    }

    /// `lookup<T>(p, r)`'s typed population operand `p`: FR-153 requires a
    /// population binding with a declared maximum, otherwise
    /// `ill_typed`/`operator-ineligible` (TC-198 L06): the operand is the
    /// wrong kind, not merely the wrong type name.
    fn lookup_population(&mut self, population: &NodeDraft) -> Result<(), SemanticCheckRefusal> {
        let value_type = self.copy_type(&population.value_type, &population.location)?;
        self.model_check(
            super::state_model::Form::Population { value_type },
            &population.location,
        )
        .map(|_| ())
    }

    /// `lookup<T>(p, r) absent m` (FR-153) over its typed operands. `r`'s own
    /// checked static type `S` (never `T`) is `reference.value_type` at
    /// evaluation time (`fsl-eval`'s `value::expression::evaluate`), so
    /// [`NodeKind::Lookup`] does not restate it. FR-153 refuses
    /// `ill_typed`/`type-mismatch` at check time when `S` does not conform to
    /// `T` (TC-198 L03's last case, "before any charge"): decided here from
    /// the package's own admitted generalization graph
    /// ([`filament_semantic_value::declaration::TypeEnvironment::conforms`]), whose
    /// admission bound makes it agree with the model's own walk at
    /// evaluation (`crate::model::population::lookup`), which still decides
    /// `S` against `T` for a runtime binding.
    fn lookup(
        &mut self,
        target: &ValueType,
        population: NodeDraft,
        reference: NodeDraft,
        absence: AbsenceMode,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let reference_type = self.copy_type(&reference.value_type, location)?;
        let target = self.copy_type(target, location)?;
        let reference_location = reference.location.clone();
        let population = self.push(population);
        let reference = self.push(reference);
        self.model_node(
            super::state_model::Form::Lookup {
                target,
                population,
                reference,
                reference_type,
                reference_location,
                absence,
            },
            location,
        )
    }

    /// Bind a one-binder form's binder to the element type of its typed
    /// collection operand `source`; returns the binder's slot and the
    /// source's collection type.
    fn bind_element(
        &mut self,
        source: &NodeDraft,
        binder: &str,
        location: &Location,
    ) -> Result<(Slot, StorageBox<CollectionType>), SemanticCheckRefusal> {
        let ValueType::Collection(source_type) = &source.value_type else {
            return Err(mismatch(location));
        };
        let source_type = source_type.clone();
        let element = self.copy_type(source_type.element(), location)?;
        let slot = self.bind_declared(
            binder,
            element,
            location,
            LocalKind::Bound,
            Some((location, 0)),
        )?;
        Ok((slot, source_type))
    }

    /// The `kind` collection of a copy of `element` within `bound`, built
    /// under this pass's bounds and storage.
    fn collection_of(
        &self,
        kind: CollectionKind,
        element: &ValueType,
        bound: Option<CardinalityBound>,
        location: &Location,
    ) -> Result<ValueType, SemanticCheckRefusal> {
        let element = self.copy_type(element, location)?;
        ValueType::collection(
            CollectionType::new(kind, element, bound),
            self.bounds(),
            self.storage(),
        )
        .map_err(|stop| self.stopped(location, &stop))
    }

    /// A one-binder query `q(x in source: body)` over its typed source and
    /// body, the binder bound at `slot`; unbinds the binder.
    fn query(
        &mut self,
        query: BinderQuery,
        (slot, source_type): (Slot, StorageBox<CollectionType>),
        source: NodeDraft,
        body: NodeDraft,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let typed = match query {
            BinderQuery::Map | BinderQuery::FlatMap => {
                // An unbounded source maps to an unbounded result (ADR-014
                // §2): no maximum exists to carry over.
                let mapped_bound = source_type
                    .bound()
                    .map(|bound| {
                        let minimum = if source_type.kind().is_unique() {
                            bound.minimum().min(1)
                        } else {
                            bound.minimum()
                        };
                        super::check::bound(minimum, bound.maximum(), location)
                    })
                    .transpose()?;
                let value_type = self.collection_of(
                    source_type.kind(),
                    &body.value_type,
                    mapped_bound,
                    location,
                )?;
                self.check_declared_type(&value_type, location)?;
                let map = node(
                    NodeKind::Query {
                        visit: Visit::Map,
                        slot,
                        name: self.slot_name(slot, location)?,
                        source: self.push(source),
                        body: self.push(body),
                    },
                    value_type,
                    location,
                );
                if query == BinderQuery::FlatMap {
                    self.flatten(map, location)?
                } else {
                    map
                }
            }
            BinderQuery::Filter => {
                let filtered = self.collection_of(
                    source_type.kind(),
                    source_type.element(),
                    source_type
                        .bound()
                        .map(|bound| super::check::bound(0, bound.maximum(), location))
                        .transpose()?,
                    location,
                )?;
                node(
                    NodeKind::Query {
                        visit: Visit::Filter,
                        slot,
                        name: self.slot_name(slot, location)?,
                        source: self.push(source),
                        body: self.push(body),
                    },
                    filtered,
                    location,
                )
            }
            BinderQuery::Forall | BinderQuery::Exists => {
                let visit = if query == BinderQuery::Forall {
                    Visit::Forall
                } else {
                    Visit::Exists
                };
                node(
                    NodeKind::Query {
                        visit,
                        slot,
                        name: self.slot_name(slot, location)?,
                        source: self.push(source),
                        body: self.push(body),
                    },
                    ValueType::Boolean,
                    location,
                )
            }
            BinderQuery::Only => {
                if source_type.kind() != filament_exact::CollectionKind::Set
                    || !matches!(source_type.element(), ValueType::ClockReference)
                {
                    return Err(mismatch(location));
                }
                let value_type = self.copy_type(&body.value_type, location)?;
                node(
                    NodeKind::Query {
                        visit: Visit::Only,
                        slot,
                        name: self.slot_name(slot, location)?,
                        source: self.push(source),
                        body: self.push(body),
                    },
                    value_type,
                    location,
                )
            }
        };
        self.unbind(1);
        Ok(typed)
    }

    fn flatten(
        &mut self,
        source: NodeDraft,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let ValueType::Collection(outer) = &source.value_type else {
            return Err(mismatch(location));
        };
        let ValueType::Collection(inner) = outer.element() else {
            return Err(mismatch(location));
        };
        if outer.kind().is_ordered() && !inner.kind().is_ordered() {
            return Err(mismatch(location));
        }
        // Flattening an unbounded outer or inner collection gives an
        // unbounded result (ADR-014 §2): the product has no maximum.
        let flattened_bound = match (outer.bound(), inner.bound()) {
            (Some(outer_bound), Some(inner_bound)) => {
                let unrepresentable = || refuse(location, CheckCause::UnrepresentableBound);
                let minimum = outer_bound
                    .minimum()
                    .checked_mul(inner_bound.minimum())
                    .ok_or_else(unrepresentable)?;
                let maximum = outer_bound
                    .maximum()
                    .checked_mul(inner_bound.maximum())
                    .ok_or_else(unrepresentable)?;
                let minimum = if outer.kind().is_unique() {
                    minimum.min(1)
                } else {
                    minimum
                };
                Some(bound(minimum, maximum, location)?)
            }
            (None, _) | (_, None) => None,
        };
        let value_type =
            self.collection_of(outer.kind(), inner.element(), flattened_bound, location)?;
        self.check_declared_type(&value_type, location)?;
        Ok(node(
            NodeKind::Flatten(self.push(source)),
            value_type,
            location,
        ))
    }

    /// Bind a `fold`/`reduce`'s accumulator and element binder over its
    /// typed source, the accumulator typed `value_type`; `identity` is
    /// whether an `identity:` is written. Returns the accumulator's and the
    /// binder's slots and the source's collection type.
    fn bind_accumulation(
        &mut self,
        (form, identity): (Accumulation, bool),
        value_type: &ValueType,
        (accumulator, binder): (&str, &str),
        source: &NodeDraft,
        location: &Location,
    ) -> Result<(Slot, Slot, StorageBox<CollectionType>), SemanticCheckRefusal> {
        let ValueType::Collection(source_type) = &source.value_type else {
            return Err(mismatch(location));
        };
        let source_type = source_type.clone();
        match (form, identity) {
            (Accumulation::Fold, false) | (Accumulation::Reduce, true) => {
                return Err(mismatch(location));
            }
            (Accumulation::Fold, true) | (Accumulation::Reduce, false) => {}
        }
        if form == Accumulation::Reduce && source_type.element() != value_type {
            return Err(mismatch(location));
        }
        let accumulator_type = self.copy_type(value_type, location)?;
        let accumulator_slot = self.bind_declared(
            accumulator,
            accumulator_type,
            location,
            LocalKind::Bound,
            Some((location, 0)),
        )?;
        let element = self.copy_type(source_type.element(), location)?;
        let binder_slot = self.bind_declared(
            binder,
            element,
            location,
            LocalKind::Bound,
            Some((location, 1)),
        )?;
        Ok((accumulator_slot, binder_slot, source_type))
    }

    /// `contains(c, v)` over its typed collection `c`, of element type
    /// `element`, and its typed item `v`: the element type admits equality.
    fn contains(
        &mut self,
        collection: NodeDraft,
        item: NodeDraft,
        element: ValueType,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        self.require_member_equality(element, location)?;
        Ok(node(
            NodeKind::Contains(self.push(collection), self.push(item)),
            ValueType::Boolean,
            location,
        ))
    }
}

impl Typer<'_> {
    /// The element type admits the equality `contains` and `removeOne` use.
    fn require_member_equality(
        &self,
        element: ValueType,
        location: &Location,
    ) -> Result<(), SemanticCheckRefusal> {
        let left = self.copy_type(&element, location)?;
        self.scope
            .types
            .check_equality_in(
                &self.units,
                EqualityOperator::Equal,
                EqualityOperand::typed(left),
                EqualityOperand::typed(element),
                &|shape: &EnumShape, bounds, storage| {
                    self.scope.enum_members_of(shape, bounds, storage)
                },
                self.bounds(),
                self.storage(),
            )
            .map(|_| ())
            .map_err(|error| match error {
                filament_semantic_value::declaration::EqualityCheckError::IllTyped(refusal) => {
                    SemanticCheckRefusal::from_ill_typed(location, refusal)
                }
                filament_semantic_value::declaration::EqualityCheckError::Stopped(stop) => {
                    self.stopped(location, &stop)
                }
            })
    }

    /// `removeOne(c, v)` over its typed collection `c`, of element type
    /// `element`, and its typed item `v`: the same kind with the bound
    /// `[max(a-1,0), b]` (FSpec FR-145-AC-11).
    fn remove_one(
        &mut self,
        collection: NodeDraft,
        item: NodeDraft,
        element: ValueType,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        self.require_member_equality(element, location)?;
        let ValueType::Collection(source) = &collection.value_type else {
            return Err(mismatch(&collection.location));
        };
        let shrunk = match source.bound() {
            Some(source_bound) => Some(bound(
                source_bound.minimum().saturating_sub(1),
                source_bound.maximum(),
                location,
            )?),
            None => None,
        };
        let value_type = self.collection_of(source.kind(), source.element(), shrunk, location)?;
        self.check_declared_type(&value_type, location)?;
        Ok(node(
            NodeKind::RemoveOne(self.push(collection), self.push(item)),
            value_type,
            location,
        ))
    }

    /// `dropFirst(c)` over a sequence or an ordered set: the same kind with
    /// the bound `[max(a-1,0), max(b-1,0)]`; a set or a bag has no first
    /// occurrence (FSpec FR-145-AC-10).
    fn drop_first(
        &mut self,
        source: NodeDraft,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let ValueType::Collection(collection) = &source.value_type else {
            return Err(mismatch(&source.location));
        };
        if !matches!(
            collection.kind(),
            CollectionKind::Sequence | CollectionKind::OrderedSet
        ) {
            return Err(ineligible(location));
        }
        let shrunk = match collection.bound() {
            Some(source_bound) => Some(bound(
                source_bound.minimum().saturating_sub(1),
                source_bound.maximum().saturating_sub(1),
                location,
            )?),
            None => None,
        };
        let value_type =
            self.collection_of(collection.kind(), collection.element(), shrunk, location)?;
        self.check_declared_type(&value_type, location)?;
        Ok(node(
            NodeKind::DropFirst(self.push(source)),
            value_type,
            location,
        ))
    }
}

/// Whether a well-typed step is in the FR-145 set-and-bag catalog: arithmetic
/// and Boolean operators, or scalar min/max over an ordered accumulator.
#[implements("NFR-141-AC-6", "FR-701-AC-3")]
fn catalogued_step(
    body: &BodyBuilder,
    step: &NodeDraft,
    accumulator: Slot,
    value_type: &ValueType,
) -> bool {
    if let NodeKind::If {
        condition,
        then,
        otherwise,
    } = &step.kind
    {
        let (Some(condition), Some(then), Some(otherwise)) =
            (body.get(*condition), body.get(*then), body.get(*otherwise))
        else {
            return false;
        };
        let NodeKind::Order(OrderingOperator::Less, _, left, right) = &condition.kind else {
            return false;
        };
        let (Some(left_node), Some(right_node)) = (body.get(*left), body.get(*right)) else {
            return false;
        };
        let is_accumulator = |operand: &NodeDraft| matches!(operand.kind, NodeKind::Local(slot) if slot == accumulator);
        let other_id = if is_accumulator(left_node) {
            *right
        } else if is_accumulator(right_node) {
            *left
        } else {
            return false;
        };
        let Some(other_node) = body.get(other_id) else {
            return false;
        };
        if other_node.value_type != *value_type
            || !is_free_of_accumulator(body, other_id, accumulator)
        {
            return false;
        }
        let branch_is_accumulator = |operand: &NodeDraft| is_accumulator(operand);
        let branch_is_other = |operand: &NodeDraft| {
            operand.value_type == other_node.value_type && operand.location == other_node.location
        };
        if !((branch_is_accumulator(then) && branch_is_other(otherwise))
            || (branch_is_other(then) && branch_is_accumulator(otherwise)))
        {
            return false;
        }
        return true;
    }
    let (left, right) = match (&step.kind, value_type) {
        (
            NodeKind::Arithmetic(Arithmetic::Add | Arithmetic::Multiply, left, right),
            ValueType::Integer,
        )
        | (
            NodeKind::Connective(Connective::And | Connective::Or, _, left, right),
            ValueType::Boolean,
        ) => (*left, *right),
        _ => return false,
    };
    let is_accumulator =
        |operand: &NodeDraft| matches!(operand.kind, NodeKind::Local(slot) if slot == accumulator);
    let (Some(left_node), Some(right_node)) = (body.get(left), body.get(right)) else {
        return false;
    };
    let other = if is_accumulator(left_node) {
        right
    } else if is_accumulator(right_node) {
        left
    } else {
        return false;
    };
    if body.get(other).map(|node| &node.value_type) != Some(value_type) {
        return false;
    }
    // Every node of the operand is in the body and none is the accumulator.
    is_free_of_accumulator(body, other, accumulator)
}

/// Whether `root` and every node below it avoid the bound accumulator slot.
fn is_free_of_accumulator(body: &BodyBuilder, root: NodeId, accumulator: Slot) -> bool {
    struct FreeOfAccumulator<'b> {
        body: &'b BodyBuilder,
        accumulator: Slot,
    }
    impl filament_walk::Walk for FreeOfAccumulator<'_> {
        type Node = NodeId;
        type Frame = ();
        type Stop = ();

        fn enter(
            &mut self,
            id: NodeId,
            children: &mut filament_walk::Children<'_, NodeId>,
        ) -> ControlFlow<(), ()> {
            match self.body.get(id) {
                Some(node) if !matches!(node.kind, NodeKind::Local(slot) if slot == self.accumulator) =>
                {
                    children.extend(filament_checked::node::NodeChildIds::new(&node.kind));
                    ControlFlow::Continue(())
                }
                _ => ControlFlow::Break(()),
            }
        }

        fn exit(&mut self, (): ()) -> ControlFlow<()> {
            ControlFlow::Continue(())
        }
    }
    filament_walk::walk(&mut FreeOfAccumulator { body, accumulator }, root).is_continue()
}

/// FR-488 "Reserved slot names": the refusal of `name` when FSpec FR-402's
/// slot decoder accepts it, at its own `span` when the declaring form records
/// one and otherwise at `location`. The decoder is contract-ir's, so the
/// reserved set is exactly the set a reader classifies as a slot parameter.
pub(crate) fn reserved_slot_refusal(
    name: &str,
    span: Option<Span>,
    location: &Location,
) -> Option<SemanticCheckRefusal> {
    reserved_slot_cause(name, span).map(|cause| refuse(location, cause))
}

/// [`reserved_slot_refusal`]'s cause, for a site that reports a bare cause.
pub(crate) fn reserved_slot_cause(name: &str, span: Option<Span>) -> Option<CheckCause> {
    if !crate::value::member::is_slot_parameter_name(name) {
        return None;
    }
    Some(CheckCause::ReservedSlotName(Box::new(ReservedSlotName {
        name: name.to_owned(),
        tag: SlotTag::of(name)?,
        span,
        binder: None,
    })))
}

/// Check a function signature's declared types and bind its parameters.
/// FR-153's `Population<T>[N]` parameter type (`ValueType::Population`) is
/// the one context that names a population binding directly, so it bypasses
/// [`Typer::check_declared_type`]: that walk (`TypeEnvironment::type_refusal`)
/// refuses `Population` everywhere else (an equality operand, an `Option`
/// payload, a collection element, a record/tuple/object-type member, or any
/// other named type), since FR-153 gives it Outputs only as the direct
/// operand of `allInstances`/`lookup`.
pub(crate) fn bind_parameters(
    typer: &mut Typer<'_>,
    parameters: &[(String, ValueType)],
    location: &Location,
) -> Result<(), SemanticCheckRefusal> {
    for (name, value_type) in parameters {
        if !matches!(value_type, ValueType::Population(_)) {
            typer.check_declared_type(value_type, location)?;
        }
        let value_type = typer.copy_type(value_type, location)?;
        typer.bind(name, value_type, location, LocalKind::Parameter)?;
    }
    Ok(())
}

/// Whether `ty` is, or holds through an option, a collection or a map's
/// values, a `Float` (the IEEE profile is needed exactly then).
pub(super) fn holds_float(ty: &ValueType) -> bool {
    let mut current = ty;
    loop {
        current = match current {
            ValueType::Float(_) => return true,
            ValueType::Option(option) => option.payload(),
            ValueType::Collection(collection) => collection.element(),
            ValueType::Map(map) => map.values(),
            _ => return false,
        };
    }
}

/// Whether `root` is, or holds through an option, a collection, a map's
/// values or a declared composite, a type `leaf` accepts. `members` gives the
/// types a composite declaration holds; each declaration is visited once.
fn reaches_leaf<'a>(
    root: &'a ValueType,
    leaf: impl Fn(&ValueType) -> bool,
    members: impl Fn(&filament_exact::NodeKey) -> Result<Vec<&'a ValueType>, filament_exact::Stop>,
) -> Result<bool, filament_exact::Stop> {
    let mut seen = BTreeSet::new();
    let mut pending = vec![root];
    while let Some(value_type) = pending.pop() {
        if leaf(value_type) {
            return Ok(true);
        }
        match value_type {
            ValueType::Option(option) => pending.push(option.payload()),
            ValueType::Collection(collection) => pending.push(collection.element()),
            ValueType::Map(map) => pending.push(map.values()),
            ValueType::Composite(declaration) if seen.insert(declaration) => {
                pending.extend(members(declaration)?);
            }
            _ => {}
        }
    }
    Ok(false)
}

#[cfg(all(test, feature = "test-heavy"))]
mod holds_float_tests {
    use super::*;

    /// The IEEE profile is needed exactly when a `Float` is declared, also
    /// behind an option, a collection or a map's values (filament-exact
    /// FR-386); a bounded quantity is not a float. No FSL criterion pins the
    /// map arm itself.
    /// FR-356-AC-7: the model-receiver reference walk reads a 100,000-deep
    /// `Option` type on a 512 KiB stack.
    #[test]
    fn a_100000_deep_option_type_is_walked_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let exec = crate::check::stage_exec::StageExec::roomy();
                let mut plain = ValueType::Integer;
                for _ in 0..100_000 {
                    plain = ValueType::option(plain, exec.bounds(), exec.storage())
                        .expect("a roomy context admits the nest");
                }
                assert!(!Typer::holds_references(&plain));
            })
            .expect("the thread spawns")
            .join()
            .expect("the walks do not overflow a 512 KiB stack");
    }

    #[test]
    fn a_float_behind_a_map_is_seen() {
        let float = ValueType::Float(filament_exact::FloatType::new(
            filament_exact::IeeeWidth::Binary64,
            filament_exact::RoundingMode::Exact,
        ));
        let map = |values| {
            ValueType::Map(std::sync::Arc::new(
                filament_exact::MapType::new(ValueType::String, values, None).expect("a leaf key"),
            ))
        };
        assert!(holds_float(&float));
        assert!(holds_float(&map(float.clone())));
        assert!(holds_float(&map(ValueType::option(map(float)))));
        assert!(!holds_float(&map(ValueType::Boolean)));
        let bounded = ValueType::BoundedQuantity(std::sync::Arc::new(
            filament_exact::BoundedQuantityType::new(
                filament_exact::UnitId::compound(Vec::new()),
                None,
                None,
            )
            .expect("in the unit"),
        ));
        assert!(!holds_float(&bounded));
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod source_scope_tests {
    use ix_trace_rs::trace;

    use super::*;
    use filament_checked::model::domain_package::DomainPackageRef;

    fn source(identity: &str) -> RawSourceRef {
        RawSourceRef::new("repo".to_owned(), identity.to_owned()).expect("a source reference")
    }

    fn port(package: &str) -> (DeclarationKey, EffectiveId) {
        (
            DeclarationKey {
                package: package.to_owned(),
                node: format!("ix://{package}/out"),
            },
            crate::check::test_exact::effective_id(None, package, &format!("ix://{package}/Sys")),
        )
    }

    /// FR-480 "Selections and imports" (QSL-1638): unit `a` binds `N` to
    /// package `x` and unit `b` binds `N` to package `y`, both declaring the
    /// Port `out`. A protocol of each unit reads its own unit's package for
    /// a whole-model role `N` and a Port role `N::out`, whichever package is
    /// selected last; the primary unit reads `a`'s.
    #[trace("FR-480")]
    #[test]
    fn a_shared_model_alias_names_each_units_own_selection_and_port() {
        let mut spellings = ModelSpellings::new(source("a"));
        for (unit, identity) in [("a", "x"), ("b", "y")] {
            let package = spellings.add_package(DomainPackageRef {
                identity: identity.to_owned(),
            });
            spellings.bind_model(&source(unit), "N", Some(package));
        }
        let scope = crate::check::family::fixtures::empty_scope()
            .with_model_spellings(spellings)
            .with_source_owners(BTreeMap::from([
                ("Pa".to_owned(), source("a")),
                ("Pb".to_owned(), source("b")),
            ]))
            .with_model_ports(BTreeMap::from([
                (("x".to_owned(), "out".to_owned()), port("x")),
                (("y".to_owned(), "out".to_owned()), port("y")),
            ]));
        let exec = crate::check::stage_exec::StageExec::roomy();
        let exact = crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage());
        for (protocol, identity) in [("Pa", "x"), ("Pb", "y"), ("Unowned", "x")] {
            let unit = scope.for_declaration(protocol, exact);
            assert_eq!(
                unit.model_selection("N")
                    .map(|selection| selection.identity.as_str()),
                Some(identity),
                "{protocol}"
            );
            let (expected_key, expected_owner) = port(identity);
            assert_eq!(
                unit.model_port("N::out"),
                Some((&expected_key, &expected_owner)),
                "{protocol}"
            );
            assert_eq!(unit.model_port("M::out"), None, "{protocol}: no alias M");
        }
    }

    /// FSpec FR-322 "Named type arguments": a unit alias is its qualified name
    /// beneath the unit, a model alias type is its own declaration, and a
    /// model scalar, though it resolves as a named type, names no alias.
    #[trace("FR-931-AC-16")]
    #[test]
    fn a_type_argument_alias_is_the_unit_s_or_a_model_alias_types_never_a_model_scalars() {
        let model_alias = crate::value::member::TypeArgumentAlias {
            package: "ix://domain".to_owned(),
            node: "ix://domain/Total".to_owned(),
        };
        let scope = crate::check::family::fixtures::scope_with(
            Default::default(),
            vec![
                ("Small".to_owned(), ValueType::Boolean),
                ("M::Total".to_owned(), ValueType::Boolean),
                ("M::Count".to_owned(), ValueType::Boolean),
            ],
        )
        .with_primary_source(source("unit"))
        .with_type_argument_aliases(
            std::collections::BTreeSet::from(["Small".to_owned()]),
            BTreeMap::from([("M::Total".to_owned(), model_alias.clone())]),
        );
        let own = scope.alias_declaration("Small").expect("the unit's alias");
        assert_eq!(own.node, "ix://unit/Small");
        assert_eq!(scope.alias_declaration("M::Total"), Some(model_alias));
        assert_eq!(scope.alias_declaration("M::Count"), None, "a model scalar");
        assert_eq!(scope.alias_declaration("Absent"), None);
    }
}
