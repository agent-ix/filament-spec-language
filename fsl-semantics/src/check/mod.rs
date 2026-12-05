// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-011 §7.3 M-5 (FR-068): the layer-3 checking half of what was
//! `value::expression`. This module owns name resolution, typing, static
//! definedness and termination checking, and the checked-output types
//! ([`FslCheckedGraph`], [`CheckedExpression`], `CheckedFunction`) whose
//! constructors are private here (ADR-011 §4's private-constructor/
//! public-accessor mechanism). The evaluation half -- `evaluate.rs`,
//! `CheckedPackage::call`, `CheckedPackage::evaluate` and the
//! argument-admission logic -- stays at layer 5 in
//! `fsl_eval::value::expression` (a private module, not resolvable as an
//! intra-doc link) (S6a), reaching this module's state only
//! through the accessor methods below, never through a private field: the
//! two modules no longer share private state (US-009).
//!
//! # `FslCheckedGraph` (S3) versus `CheckedPackage` (S4) (ADR-013 T-1, FR-087,
//! S-3a)
//!
//! This module's own checked-output type is [`FslCheckedGraph`]: the S3
//! checker's stage output, produced by [`PackageDeclarations::check`].
//! `CheckedPackage` (the S4 in-process link step's output, `FslCheckedGraph`
//! plus the checked dependency closure) is a *different*, canonical type,
//! defined in the layer-4 crate `fsl-package`, not here -- `check` defines
//! no `CheckedPackage` type, method or field, and this crate cannot import
//! `fsl-package`, which depends on it (FR-087-AC-9/TC-256): the
//! `CheckedPackage::call`/`CheckedPackage::evaluate` references in this
//! module's own doc comments name the layer-5 `CheckedPackageEvaluation`
//! methods on `fsl_package::CheckedPackage`, which reach this module's state
//! only through its FSL graph-typed field and its `graph()` accessor.
//!
//! # The interim `model` -> `check` edge is closed (ADR-011 §7.3 M-2)
//!
//! FR-068 (M-5) left an interim `model` -> `check` edge: `model::checked_dispatch.rs`
//! and `model::conformance.rs` imported thirteen names this module defined
//! (`DispatchCandidate`/`DispatchOperation`/`DispatchTable`/
//! `PackageDeclarations` and
//! `established_field_fact`/`Connective`/`Established`/`Location`/`Node`/
//! `NodeKind`/`OrderedKind`/`Origin`/`ProvedInterval`) directly from
//! `crate::check`, not through `crate::value`'s aggregate re-export -- a
//! legible `model` (layer-3-earlier) -> `check` (layer-3-later) reverse
//! edge, forbidden by §6.1's intra-layer-3 order, declared rather than
//! hidden (FR-068-AC-9/FR-068-CON-5; see FR-068's Behavior section, "The
//! interim `model` -> `check` edge," now superseded).
//!
//! **M-2 closes it.** `model::checked_dispatch` moved to this
//! module's own `checked_dispatch` submodule (a private module, not
//! resolvable as an intra-doc link, matching this crate's own convention;
//! see [`checked_dispatch_operation`] for its re-exported entry point), and
//! refinement consumes retained source facts inside this module's own
//! private `field_refinement` submodule. `check` (layer-3-later)
//! importing from `model` (layer-3-earlier) is the *forward* direction
//! §6.1's order permits, not a reverse edge, so `model_check_edges`
//! (`xtask`'s TC-176 scan) is empty from here on. `grep -rn "use crate::check"
//! src/model/` finds nothing.
//!
//! # `family.rs`
//!
//! **Amended, PR #282 review F4:** FR-068's move surface now names
//! `family.rs` explicitly, alongside `check`, `evaluate`, `facts`, `ir`,
//! `mod` itself, `refusal` and `termination` -- an omission in the
//! requirement's original text, not a deliberate exclusion: this module
//! carries a `family` submodule with the function family's checking code
//! (see `family`'s own module doc). Node identity is `lowering`'s and
//! `node_key`'s (FR-092/FR-093).
//! Without it, `check`'s real import graph would reach back into
//! `value::expression::family`, which FR-068-AC-3 forbids.

// FR-068 itself names both the destination module (`check`) and the moved
// file (`check.rs`, holding `Typer`/`Scope`/`bind_parameters` -- name
// resolution and typing) -- the inception is the spec's own naming, not an
// accidental collision this file introduced.
use filament_checked::node::NodeKind;
use ix_trace_rs::implements;
mod abstraction;
mod assemble;
mod call_target;
mod capability;
#[allow(clippy::module_inception)]
mod check;
mod checked_dispatch;
mod claims;
mod clock_order;
mod composition;
mod dispatch_link;
pub mod evaluator;
pub mod footprint;
mod guarantee;
mod numeric_conversion;
mod rust_syntax;
pub use abstraction::{
    AbstractionKey, AbstractionRefusal, AuthoredBinding, CheckedAbstractionRelation,
    CheckedBinding, CheckedFrameBinding, CheckedOperationContractReferences,
    CheckedOperationPopulation, FrameBinding, FrameNodes, MalformedEntry, ObjectBinding,
    OperationKey, PopulationBinding, RustField, RustParameter, RustPath, RustReceiver,
};
pub use abstraction::{AbstractionNodeRefusal, AbstractionNodes};
pub use clock_order::{clock_part_order, ClockConstraintOrder, ClockStepOrder, SlotMaximum};
pub use composition::{
    composition_components, CheckedComponent, CheckedComposition, ClauseRef, ComponentGuaranteeKey,
    ComponentPackages, ComponentSubject, CompositionClauseFacts, CompositionCycle,
    CompositionGraphErrorCode, CompositionGraphRefusal, CompositionGuarantee, CompositionItem,
    CompositionName, CompositionPremise, CompositionRefusal, CompositionSlot, CompositionSlotKey,
    CompositionSpans, CompositionSupply, ItemPlacement, MalformedMember, ReadClause, ReadComponent,
    ReadComposition, ReadGuaranteeMember, ReadPremise, ReadSupply,
    GUARANTEE_POWERSET_COMPOSITION_PROFILE,
};
pub use dispatch_link::PendingLinks;
pub use extension::{ExtensionCause, NamedDeclaration};
pub use guarantee::{
    check_member_values, granularity_spelling, kind_spelling, CheckedImplementationGuarantee,
    ClauseConstraint, Correspondence, EnvironmentMember, ExtentClass, GuaranteeClause,
    GuaranteeItemRefusal, GuaranteeName, GuaranteeRefusal, GuaranteeSlot, GuaranteeSpans, ItemKind,
    MeasureValue, MemberValues, ProgressMeasure, ProgressMember, ReadEnvironment, ReadGuarantee,
    ReadProgress, RustMember, SlotBacking, SlotKey, SlotRole, SubjectOperation, Supplies,
};
pub use rust_syntax::{field_defect, identifier_defect, path_defect, PathDefect};
mod facts;
mod family;
// The scalar limits of a caller that bounds nothing itself, for the model
// layer's kernel admissions (a Text snapshot value's retention).
pub(crate) use family::SCALAR_LIMITS_UNLIMITED as UNBOUNDED_SCALAR_LIMITS;
mod field_refinement;
mod identity;
mod model_conformance;
mod model_gate;
mod model_spelling;
pub(crate) use model_spelling::PackageTable;
mod navigation;
// The nested expression forms of TC-415, shared by this crate's tests and the
// package emitter's tests, so only `test-support` exposes them.
#[cfg(any(test, feature = "test-support"))]
pub mod depth_forms;
// The sealed unions the evaluator's and replay's union tests run over,
// hand-built rather than compiled from a checked package.
#[cfg(any(test, feature = "test-support"))]
pub mod union_fixture;
// `imports` has no production caller yet (E3 imported-name resolution,
// FR-087-AC-13). Only the layer-4 reader's tests use it, so it is public
// only under `test-support` (no test-only `pub`).
#[cfg(any(test, feature = "test-support"))]
pub mod imports;
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) mod imports;
pub(crate) mod ir;
mod key_order;
mod temporal_source;
pub use key_order::{node_keys_within, source_use_text_order, SourceUseKeyOrder};
pub use temporal_source::{SourcePreparedCheckRefusal, SourceUseIdentity};
mod layer;
pub(crate) mod lowering;
pub(crate) use assemble::variant_type_declarations;
pub(crate) use lowering::record_node_key;
pub use lowering::type_invariant_site;
pub use lowering::{protocol_site, ProtocolSite, RelatedSide};
mod extension;
mod hybrid;
mod hybrid_locus;
mod hybrid_synthesis;
mod hyper_clause;
mod node_key;
pub mod node_path;
mod observation;
mod operation_body;
mod operation_clause;
mod probabilistic;
mod profile;
mod reward_evaluator;
pub use reward_evaluator::{RewardEvaluationFailure, RewardEvaluator};
mod protocol_clause;
mod protocol_controls;
mod protocol_memory;
mod protocol_obligation;
mod protocol_reference;
mod protocol_relationship;
mod protocol_requirement;
mod protocol_slots;
mod references;
mod refinement;
mod refusal;
mod region;
mod reward_validation;
pub(crate) mod step_read;
#[cfg(any(test, feature = "test-support"))]
/// Test-only helpers for S3 check fixtures.
pub mod test_support {
    use filament_exact::{Integer, Meter, Value};

    use super::{FslCheckedGraph, Reward, RewardEvaluationFailure, RewardEvaluator};

    /// Explicit test fixture for checker tests that assert no reward value.
    pub struct ZeroRewardEvaluator;

    impl RewardEvaluator for ZeroRewardEvaluator {
        fn evaluate(
            &self,
            _graph: &FslCheckedGraph,
            _reward: &Reward,
            _arguments: Vec<Value>,
            _meter: &mut Meter,
        ) -> Result<Value, RewardEvaluationFailure> {
            Ok(Value::Integer(Integer::from(0_i64)))
        }
    }
}
mod settings;
mod source_model;
pub use source_model::{
    package_of_source_rows, source_identity, source_type_node_key, SourceRowField, SourceRowObject,
    SourceRowOperation, SourceRowParameter,
};
mod finite_domain;
mod plan_value;
pub(crate) mod state_clause;
mod state_graph_claim;
mod state_model;
mod step_simulation;
mod sum_case;
mod synthesis;
pub use hybrid_synthesis::{CheckedHybridSynthesis, HybridPlanGoal};
pub use synthesis::{
    CheckedPlan, CheckedSynthesis, CheckedSynthesisClaim, PlanOperation, PlanPopulation, PlanShape,
};
mod task_set;
mod temporal_clause;
mod terminal;
mod time_units;
pub use time_units::is_clock_unit_node;
mod timed_model;
pub use probabilistic::{
    ActivationGuard, Bound, BoundedMeasure, CheckedPredicate, CheckedProbabilisticClaim,
    CheckedProbabilisticModel, CheckedTemporalFormula, ClaimActivation, ClaimClockPart,
    ClaimMemberPath, ClaimNormalForm, ClaimReadFault, ClaimReads, Confidence, ConfidenceFault,
    Delay, DelayDistribution, DelayFault, Event, FairnessRead, FractionMeasure, ModelSubjectRef,
    OverBinding, PackageEachActivation, PackageGuard, PackageProbabilityClaimBody,
    PackageProbabilityClaimForm, PreconditionSite, ProbForm, ProbScheduler, ProbabilisticCause,
    ProbabilisticDeclaration, ProbabilisticFeature, ProbabilisticOperation, QualitativeForm,
    RandomParameter, ReachTarget, Reward, SchedulerRead, Statement, SupportValue,
    TimeTypeMismatchReason, WeightOwner, Weighting, Workload,
};
pub use probabilistic::{
    PackageDelay, PackageDelayFamily, PackageLiteral, PackageProbabilistic,
    PackageProbabilisticRefusal, PackageRandomParameter, PackageReward, PackageSupport,
    PackageWeight, PackageWorkload, ReadReward,
};
pub use state_model::StateModelRefusal;
pub use sum_case::{mint_union_member_key, ExhaustivenessObligation, SumCaseCause};
pub use task_set::{
    Arrival, CheckedScheduleClaim, CheckedTaskSets, Criticality, ModeSwitch, Release,
    ScheduleClaim, SchedulingPolicy, Task, TaskSet, TaskSetDeclaration, TaskSetUnit, Wcet,
};
#[cfg(any(test, feature = "test-support"))]
pub mod stratum;
mod termination;
pub mod wire_id;
pub use refinement::{
    observation, AbstractSide, AbstractStepClass, AbstractStepKind, ChannelStepKind,
    CheckedRefinement, CheckedRow, FieldRow, HistoryRow, HistoryUpdate, KeyedCatalogClass,
    KeyedClassCatalog, KeyedMemoryClass, LabelStep, ListDefect, ListDefectKind, MemoryStepKind,
    ObjectRow, PopulationRow, PopulationUse, PopulationValue, ProtocolStepKind,
    RefinementCatalogClass, RefinementCatalogNode, RefinementCause, RefinementClassCatalog,
    RefinementDeclaration, RefinementFairness, RefinementFairnessOrigin, RefinementRefusal,
    RefinementStepSource, RefinementSupport, RefinementThreadTarget, RefinementV2Emission,
    RefinementV2EncodingError, RoleStepKind, RowClass, RowObservation, StepClass, StepLabel,
    StepRow, StepTarget, UnsupportedFeature,
};
pub use terminal::{
    terminal_predicate_site, CheckedTerminal, CheckedTerminalPredicate, TerminalClauseDeclaration,
    TerminalClauseKind, TerminalDeclaration, TerminalKeys, TerminalMismatch, TerminalMode,
    TerminalNode, TerminalRefusal,
};
pub(crate) mod type_form;
mod type_invariant;
pub use type_invariant::{
    CheckedTypeInvariant, TypeInvariantDeclaration, TypeInvariantRefusal, TypeSlot,
};

use filament_checked::model::domain_package::DomainPackageRef;
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub use check::FormedUnits;
pub(crate) use check::NamedScope;
use check::{bind_parameters, reserved_slot_refusal, Typer};
// `Signature` is public only under `test-support`: the layer-5 evaluator's
// tests build the resolved `Signature` `declarations_for` takes as
// `own_signature`; no shipped caller outside `check` names it.
#[cfg(any(test, feature = "test-support"))]
pub use check::{Signature, Signatures};
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use check::{Signature, Signatures};
use facts::Definedness;
use filament_exact::Identifier;

use crate::family::FamilyContract;
use filament_exact::{Cancel, ValueType};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_forms::{ClauseKind, Expression, FunctionDeclaration};
use fsl_foundation::diagnostic::{Locus, StageFailure};
use fsl_foundation::source::node_table::{
    scoped, standalone, DebugTable, DebugWith, Maybe, NodeKeyDebug, NodeList, NodeMap,
    NodeValueMap, Seq, ValueMap, With,
};
use fsl_foundation::source::provenance::SourceRegion;

pub use lowering::use_capture::{
    SourceUseBudget, SourceUseLocation, SourceUseLocations, SourceUseLocus, SourceUseRefusal,
    SourceUseRefusalCode, SourceUseRoot, SourceUseRoots,
};
use std::fmt;

pub use check::Scope;
pub use claims::{
    ClaimSite, PathConditionView, PathGuard, RequirementMap, RequirementRecord, ResultBound,
    SiteGuard, SitePathConditionView, ValueClaim,
};
pub use family::{CheckedDeclaration, ValueDeclarations, ValueFunctionFamily};
pub use model_gate::{ModelFamily, ModelGateRefusal, OwnerKind};
pub use profile::{
    integer_division_role, resolve_integer_division, resolve_profiles, ProfileCause, ProfileRefusal,
};
// Named only by `fixtures::measure_resolved`'s return type.
#[cfg(any(test, feature = "test-support"))]
pub use family::DeclarationMetrics;
pub use lowering::{
    model_root_key, AdmittedModel, ForeignView, ModelClause, SemanticGraph, SemanticNode,
    SourceCollection, SourceEnumDeclaration, SourceEnumMember,
};
pub use node_key::quantity_spelling;
pub use node_key::{
    AbstractionTerm, ExtensionClauseTerm, ExtensionTerm, FrameEntry, ObjectEntry, PopulationEntry,
    StepReadTerm,
};
pub use node_key::{
    AggregateTerm, ApplicationTerm, Binding, BindingValue, BodyTerm, FrameDeletesScoped,
    FrameField, FrameModifies, FrameScope, FrameTerm, GroupMember, GroupTerm, InvalidModelOwner,
    InvalidSourceOwner, LawRole, LeafSegment, LeafTerm, LiteralValue, MemberTerm, ModelOwner,
    NodeKeyRefusal, NodeRef, NodeTag, Operation, OperationLaw, OperationLeaf, OperationMode,
    Operator, Owner, SourceOwner, TupleMember, TupleTerm,
};
pub use node_key::{
    ClauseEntry, ComponentEntry, CompositionRule, CompositionTerm, PremiseEntry, SupplyEntry,
};
pub use node_key::{
    EnvironmentEntry, ImplementationGuaranteeTerm, MeasureEntry, ProgressEntry, SuppliesEntry,
};
pub use node_path::BuiltinScalar;

/// Carry a declared node identity from an admitted package name and its
/// explicit, ordered path segments. An opaque IR declaration string is one
/// segment; callers must not split it into inferred scopes.
pub(crate) fn declared_node_key(
    package: String,
    declared_path: Vec<String>,
    ordinal: u64,
) -> Result<filament_exact::NodeKey, filament_exact::InvalidNodeKey> {
    node_path::node_key(&package, node_path::declared_path(declared_path)?, ordinal)
}

/// Mint a producer-selected structural identity under FSpec FR-322's
/// `{package, path, ordinal}` rule. This includes the special clock-binding
/// path and recursion-group members, whose paths are producer-selected.
pub fn structural_node_key(
    package_name: &str,
    path: Vec<filament_exact::PathSegment>,
    ordinal: u64,
) -> Result<filament_exact::NodeKey, filament_exact::InvalidNodeKey> {
    node_path::node_key(package_name, path, ordinal)
}

/// The structural identity S3 assigns to the `ordinal`th clock-place
/// template in a package (FSpec FR-322 "Timed-model nodes").
pub(crate) fn clock_place_node_key(
    package_name: &str,
    ordinal: u64,
) -> Result<filament_exact::NodeKey, filament_exact::InvalidNodeKey> {
    node_path::node_key(package_name, node_path::clock_place_path()?, ordinal)
}

/// The kernel type of `Reference<Clock>` (FR-230-AC-71): filament-exact's
/// clock-place reference, never an object reference.
pub(crate) fn clock_reference_type() -> filament_exact::ValueType {
    filament_exact::ValueType::ClockReference
}

/// Effective object type identity carried by a canonical clock-place reference.
///
/// Model evaluators use this identity when translating a retained
/// `ClockPlaceReference` into the common reference-key form used by candidate
/// enumeration.
pub fn clock_reference_target() -> filament_exact::EffectiveId {
    filament_exact::EffectiveId::new(
        None,
        filament_exact::OriginalDeclarationKey::new("filament/native", "Clock"),
    )
}

/// Mint a derived node under FSpec FR-322's non-group path rule:
/// `[node_tag, semantic_form, ...operands]` in the containing package.
/// Recursion-group members use their producer-chosen path instead.
pub fn derived_node_key(
    package_name: &str,
    node_tag: NodeTag,
    semantic_form: &str,
    operands: Vec<filament_exact::PathSegment>,
    ordinal: u64,
) -> Result<filament_exact::NodeKey, filament_exact::InvalidNodeKey> {
    node_path::node_key(
        package_name,
        node_path::derived_path(node_tag, semantic_form, operands)?,
        ordinal,
    )
}

/// The structural key of the built-in `scalar` type (FSpec FR-322), ordinal 0.
pub fn builtin_scalar_type_key(
    package_name: &str,
    scalar: BuiltinScalar,
) -> Result<filament_exact::NodeKey, filament_exact::InvalidNodeKey> {
    node_path::node_key(package_name, node_path::builtin_scalar_path(scalar)?, 0)
}

/// The operands of a `clock_predicate` expression's structural path
/// (FSpec FR-322 "Clock-reading predicate expression"), given each part's
/// data predicate and its constraints in their declared order. The checker
/// and the package writer both key the node with these operands, so a claim
/// that names the node holds one key in both.
#[implements("FR-254-AC-14")]
pub fn clock_predicate_operands<'k>(
    parts: impl IntoIterator<
        Item = (
            &'k filament_exact::NodeKey,
            Vec<&'k filament_exact::NodeKey>,
        ),
    >,
) -> Vec<filament_exact::PathSegment> {
    use filament_exact::PathSegment;
    let mut operands = vec![PathSegment::Text("parts".to_owned())];
    for (index, (predicate, constraints)) in parts.into_iter().enumerate() {
        if index > 0 {
            operands.push(PathSegment::Text("next_part".to_owned()));
        }
        operands.push(PathSegment::Text("predicate".to_owned()));
        operands.push(PathSegment::Node(predicate.clone()));
        if !constraints.is_empty() {
            operands.push(PathSegment::Text("constraints".to_owned()));
            operands.extend(constraints.into_iter().cloned().map(PathSegment::Node));
        }
    }
    operands
}

/// Append a binding's name to the key operands of a closed timed body
/// (FSpec FR-322 "Timed-model nodes"). The checker and the package writer
/// build a timed node's key through these three functions, so a node holds
/// one layout in both; each supplies the literal text its own term spells.
pub fn push_timed_binding(operands: &mut Vec<filament_exact::PathSegment>, name: &str) {
    operands.push(filament_exact::PathSegment::Text(name.to_owned()));
}

/// The ordinal of a timed node's key: a `clock_constraint` is its content, so it
/// takes none (FSpec FR-322 "Clause nodes"); any other timed node keeps the
/// ordinal the checker minted. The checker predicts, and the package writer
/// writes, a timed node's key with this one rule.
#[implements("FR-254-AC-14")]
#[must_use]
pub fn timed_node_ordinal(semantic_form: &str, minted: u64) -> u64 {
    if semantic_form == "clock_constraint" {
        0
    } else {
        minted
    }
}

/// Append the node a timed body's reference names to its key operands.
pub fn push_timed_reference(
    operands: &mut Vec<filament_exact::PathSegment>,
    target: &filament_exact::NodeKey,
) {
    operands.push(filament_exact::PathSegment::Node(target.clone()));
}

/// Append a timed body's literal to its key operands: the node of its type,
/// then its text.
pub fn push_timed_literal(
    operands: &mut Vec<filament_exact::PathSegment>,
    type_node: &filament_exact::NodeKey,
    text: &str,
) {
    operands.push(filament_exact::PathSegment::Node(type_node.clone()));
    operands.push(filament_exact::PathSegment::Text(text.to_owned()));
}

/// The structural key of FSpec's built-in Rational scalar type (FSpec FR-322).
/// Timed tick sources use this primitive literal type even when the checked
/// unit contains no other rational expression from which S4 could discover it.
pub fn builtin_rational_type_key(
    package_name: &str,
) -> Result<filament_exact::NodeKey, filament_exact::InvalidNodeKey> {
    builtin_scalar_type_key(package_name, BuiltinScalar::Rational)
}

/// The structural key of FSpec's built-in Integer scalar type (FSpec FR-322): the
/// symbolic element selector of a `clock_place` slot step (FSpec FR-322
/// "Timed-model nodes") references it.
pub fn builtin_integer_type_key(
    package_name: &str,
) -> Result<filament_exact::NodeKey, filament_exact::InvalidNodeKey> {
    builtin_scalar_type_key(package_name, BuiltinScalar::Integer)
}

/// The structural key of FSpec's built-in Boolean scalar type (FSpec FR-322): the
/// result bound of a task-set claim's requirement record (FSL FR-246-AC-4),
/// whose claim node sits beside the semantic graph.
pub fn builtin_boolean_type_key(
    package_name: &str,
) -> Result<filament_exact::NodeKey, filament_exact::InvalidNodeKey> {
    builtin_scalar_type_key(package_name, BuiltinScalar::Boolean)
}

/// The structural key of the built-in String scalar type. A requirement
/// record's occurrence role is a `String` literal of this type.
pub fn builtin_string_type_key(
    package_name: &str,
) -> Result<filament_exact::NodeKey, filament_exact::InvalidNodeKey> {
    builtin_scalar_type_key(package_name, BuiltinScalar::String)
}

/// The structural key of FSpec's built-in Text scalar type (FSpec FR-322).
/// Timed source metadata uses this primitive even when no source expression
/// already caused its scalar node to enter the checked graph.
pub fn builtin_text_type_key(
    package_name: &str,
) -> Result<filament_exact::NodeKey, filament_exact::InvalidNodeKey> {
    builtin_scalar_type_key(package_name, BuiltinScalar::Text)
}
// PR #303 review, finding N7b: `empty_scope`/`root_location` used to be
// defined twice -- once here (`check::family`'s own `checking_tests`
// module) and once more, byte-for-byte, in `value::expression::family`'s
// `family_contract_tests` module. Both build the same `Scope`/`Location`
// this crate already defines once; re-exporting the one real definition
// removes the second copy instead of letting it drift.
//
// `declarations_for` joined this list in PR #303 review round 3 (finding
// F6): the same duplication, for a `ValueDeclarations` test fixture, with
// two different parameter shapes.
//
// `check_context` and the constant are test-support views of
// `pub(crate)` items (`CheckContext::new`, `SCALAR_LIMITS_UNLIMITED`), so
// the layer-5 evaluator's tests reach them without widening the items.
#[cfg(any(test, feature = "test-support"))]
pub use family::fixtures::{
    admitted_source, check_context, declaration, declaration_signature, declarations_for,
    empty_scope, fixture_source, json_depth, limits, measure_resolved, received_kernel_causes,
    root_location, scope_with, SCALAR_LIMITS_UNLIMITED,
};
pub use ir::{
    CheckedChildren, CheckedNode, EqualityConversionEdgeIdentity, EqualityDimensionIdentity,
    EqualityDimensionRole, EqualityDimensionTermIdentity, EqualityOperandTypeFact,
    EqualityOperandTypeIdentity, EqualityProducerData, EqualityProducerIdentity,
    EqualityUnitIdentityFact, EqualityUnitOperandRole, EqualityUnitTypeFact, Node, NodeChildIds,
    NodeId, Slot,
};

pub use assemble::model_operation_table;
#[cfg(any(test, feature = "test-support"))]
pub use assemble::model_type_environment;
pub(crate) use assemble::{dense_model_data_environment, state_object_environment};
pub use assemble::{
    AdmittedImport, AssemblyCause, AssemblyError, AssemblyLimits, AssemblyRefusal, AssemblyRun,
    ClockReadingDeclaration, ClockSite, ClockSlot, ClockTypePosition, ClockUse,
    DimensionEquivalence, EquivalenceClasses, EquivalenceFault, EquivalenceRetained,
    SourceObjectFault, TimedDeclaration, TopologyFault, TopologyRetained, DEFAULT_DECIMAL_SCALE,
};
pub use capability::{
    Capability, DeclarationFamily, NegotiationCause, NegotiationOutcome, UnknownCapabilityLabel,
};
pub use check::{
    DecimalLiteralLimits, DispatchOperation, EnumBinding, ModelRecords, PackageDeclarations,
    ResolvedSignatures, VariantCaseDeclaration, VariantTypeDeclaration,
};
#[cfg(any(test, feature = "test-support"))]
pub use checked_dispatch::checked_dispatch_selected_operation;
pub use checked_dispatch::{
    checked_dispatch_operation, object_type_supertypes, DispatchBridgeRefusal, DispatchRoot,
    MissingClauseField, OperationClauses,
};
/// A clock role's configuration, as a request's `clocks` member writes it and
/// [`PackageDeclarations::with_clock_configurations`] takes it (FR-640).
pub use filament_contract_model::ClockConfiguration;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
pub use operation_body::OperationBodyDeclaration;
pub use operation_clause::{CheckedOperationClause, OperationClauseDeclaration};
pub use region::DeclarationRegions;
pub use settings::{
    checking_bounds, environment_bounds, set_checking_bound, set_environment_bound,
};
pub use state_clause::{
    AttemptDeclaration, CheckedOperationFrame, CheckedStateClause, ClauseOperation,
    OperationSelection, PopulationDomain, ProtocolClauseFamily, StateClauseDeclaration,
};
pub use step_simulation::StepSimulationEntry;
pub use type_form::{I128Limit, IntegerOutsideI128, IntegerSite, TypeFormFault};
// PR #300 review finding 4: `mint_type_declaration_identity` was `pub(super)`
// in `identity` for the same reason: no consumer outside `check` minted an
// identity directly. `mint_variant_id` itself has since moved to
// `crate::value::enumeration` (OQ-F ruling): it is `pub` there because
// `check.rs`'s own literal resolution (`Typer::name`) mints a `VariantId` for
// an enum-member literal the same way `identity::to_kernel_value_type`'s C-26
// conversion does, and both are `check`-core call sites of one canonical
// function rather than two.
pub use field_refinement::RefinementObligation;
/// Checked declaration discriminants and channel premises read by later layers.
pub use fsl_forms::QuantifierKind;
pub use hybrid::{
    hybrid_horizon, ArithmeticOp, CaptureIndex, CheckedFunctionRef, CheckedHybridClaim,
    CheckedHybridModel, CheckedMode, CheckedTransition, CompareOp, ContinuousVariable,
    HorizonOutOfRange, HybridActivation, HybridCapture, HybridCause, HybridClaimDeclaration,
    HybridClock, HybridDeclaration, HybridFairness, HybridFormula, HybridHorizon, HybridInterval,
    HybridModelIndex, HybridTerm, InitialEntry, IntervalSource, LogicOp, MalformedReason,
    ModeIndex, ResetConstraint, TransitionIndex, VariableClass, VariableIndex,
};
pub use hybrid_locus::{HybridTermHome, HybridTermNode};
#[cfg(any(test, feature = "test-support"))]
pub use hyper_clause::check_hyper_clauses;
pub use hyper_clause::{
    decodable_argument, operation_text, ArgumentRead, AtomSlot, CheckedFiniteHyperClause,
    CheckedFiniteTraceQuantifier, CheckedHyper, CheckedHyperClause, CheckedModelRelation,
    CheckedQuantifier, CheckedStepPredicate, CopyGenerator, CopyGroup, HyperCause,
    HyperDeclaration, HyperDeclarations, HyperForm, HyperIdentity, HyperTraceFamily,
    HyperUnsupported, MatchPart, ModelAlias, ObjectParameter, OperationContractClaim,
    PackageAlignSkip, PackageHyperForm, PackageHyperParameter, PackageHyperQuantifier,
    PackageMatchConjunct, StepRead, STUTTER_TEXT,
};
pub use identity::{
    to_kernel_value_type, CheckedClauseKind, CheckedTypeNode, CompositeForm,
    CorrespondenceConflict, InvalidSumVariants, ModelCorrespondence, ScalarShape, SumVariant,
    SumVariants,
};
pub use ir::{
    CollectionLoss, CollectionProperty, DispatchCandidate, DispatchProducerDecision, DispatchTable,
};
pub use model_conformance::ModelConformanceFailure;
pub use navigation::{EndDeclaration, RelationshipDeclaration, Relationships};
pub use profile::{AssuranceProfile, TemporalProfile};
pub use protocol_clause::{
    CausalEdge, CheckedAttempt, CheckedAwait, CheckedControl, CheckedControlTree,
    CheckedJoinPolicy, CheckedOperationNodes, CheckedOutstanding, CheckedOwner, CheckedParallel,
    CheckedProtocol, CheckedProtocolBinderKey, CheckedProtocolNodeKeys, CheckedRole, CheckedVia,
    ControlStep, EdgeKind, Port, PortRef, ProtocolNodeId,
};
pub use protocol_controls::{CheckedChannel, CheckedOrdering};
pub use protocol_memory::{
    AccessClass, CheckedAccess, CheckedFence, CheckedMemory, CheckedParallelMemory,
};
pub use protocol_obligation::{
    CaptureOwner, CaptureStage, CheckedActivation, CheckedBinder, CheckedCapture, CheckedCommit,
    CheckedCompensation, CheckedDeadline, CheckedObligations, CheckedRecovery, CheckedRetry,
    ObligationCause, ObligationOwner, ObligationStage, ReadClass,
};
pub use protocol_relationship::CheckedRelationship;
pub use protocol_requirement::CheckedRequirement;
pub use protocol_slots::{
    CheckedCase, CheckedChoice, CheckedLifetime, CheckedLoopProof, CheckedNodeBody, CheckedReaders,
    CheckedRelated, CheckedRepeat, CheckedReplicatedRole, CheckedScheduling, CheckedSlotBinder,
    CheckedSlots, CheckedTerminalMember,
};
pub use refusal::{
    imported_source_location, AliasKind, AmbiguousMember, AmbiguousQualified, ArmFault, ChannelEnd,
    CheckCause, CheckingLimitKind, CheckingStage, ClockSelectionFault, DispatchFunctionRole,
    DispatchLinkCause, DispatchSubtypeFailure, Edge, ExcludedClauseForm, ExecutionPointRefusal,
    Hollow, IdentityForm, IdentityNode, IdentityObserving, InvalidDispatchDeclaration, JoinFault,
    KeyFault, MeasureObligation, MemberCandidate, NavigationBound, Obligation, ObservationReason,
    OperandText, PlanParameterOrigin, PredicateRole, ProtocolAnchorCause, ProtocolCheckRefusal,
    ProtocolConstruct, ProtocolReferenceCause, ProvedInterval, QualifiedCandidate,
    RefusedProtocolDependency, RelatedEnd, ReservedSlotName, SemanticCheckRefusal,
    ShadowedDeclaration, SlotKind, SlotTag, StageLimitCause, StateGraphCause, TaskSetDefect,
    TaskTimeMember, TemporalCause, TimeUnitCause, TimedConstruct, TimedOmission,
    UnwrittenTimedMember,
};
pub use state_graph_claim::{
    state_graph_predicate_site, CheckedPredicateBody, CheckedStateGraphClaim,
    CheckedStatePredicate, OverParameter, PackagePredicate, PackageStateGraphForm,
    PackageStateGraphKind, PackageStatePredicate, StateGraphClaim, StateGraphDeclaration,
    StateGraphFamily, StateGraphForm, StatePredicate,
};
#[cfg(any(test, feature = "test-support"))]
pub use temporal_clause::check_clauses;

pub use fsl_forms::AggregateComparison;
pub use lowering::{
    clock_field_member_type, collection_kind, source_object_owner_chain, CollectionShape, PlaceRow,
    PlaceStep, SelectedModelUnion, SelectedModelUnionCase, SelectedModelUnionPayload,
    SourceClockEntry, SourceClockMembers,
};
pub use temporal_clause::{
    Activation, AggregateKind, AggregateWindow, BinaryTemporal, CaptureSite, CheckedAggregate,
    CheckedFormula, CheckedInterval, CheckedOperator, CheckedProtocolFairness,
    CheckedProtocolTarget, CheckedTemporalClause, ClockUnitSelection, DurationWindow, FormulaNode,
    FormulaNodeId, ModelTimeBinding, ModelTimeSource, TemporalClaim, TemporalDeclaration,
    TemporalDeclarations, TemporalSelection, TemporalTraceFamily, TimeNominalForm, TimeNominalNode,
    TimeNominalOrigin, TimeSourceKind, TimedPropertyForm, UnaryTemporal, DEFAULT_CLOCK_ROLE,
};
pub use temporal_clause::{
    PackageClauseForm, PackageClauseRefusal, PackageFormulaNode, PackagePropertyRefusal,
};
pub use timed_model::{
    invariant_site, CheckedTimedPredicate, ClockConstraint, ClockField, ClockGuard, ClockId,
    ClockOp, ClockParameterRange, ClockReset, ClockResets, CollectionWrite, ConstraintNodes,
    ConstraintTargetNodes, ConvexPart, ElementBinding, GuardNodes, InvariantNodes, PartNodes,
    QuantifiedFamily, ResetNodes, ResetTargetNodes, SlotRef, SlotSelection, StateAlternative,
    TimeInvariant, TimedClauseNodes, TimedModel, TimedSite, Urgency, Written,
};

/// A checked function.
struct CheckedFunction {
    /// FR-062/FR-065: the function node's FR-092 key, minted once at check
    /// (`lowering`), independent of this function's position in the
    /// package's function list.
    identity: filament_exact::NodeKey,
    body: ir::CheckedBody,
    slots: usize,
    /// Compound units the body's checked typing formed; evaluation needs
    /// these identities to read compound conversion sources and targets.
    formed_units: FormedUnits,
}

impl DebugWith for CheckedFunction {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            identity,
            body,
            slots,
            formed_units,
        } = self;
        f.debug_struct("CheckedFunction")
            .field("identity", &NodeKeyDebug(identity, table))
            .field("body", &body)
            .field("slots", &slots)
            .field("formed_units", &formed_units)
            .finish()
    }
}

impl std::fmt::Debug for CheckedFunction {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// Every checked function with its signature, index-aligned by construction:
/// [`Self::new`] is the only way in, and it splits one list of
/// pairs, so a position names the same function in both halves.
struct CheckedFunctions {
    /// Each function's signature, indexed by name once.
    signatures: Signatures,
    bodies: Vec<CheckedFunction>,
    /// Each identity's first position, so a by-identity lookup is a map
    /// lookup, not a scan.
    by_identity: BTreeMap<filament_exact::NodeKey, usize>,
}

impl DebugWith for CheckedFunctions {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            signatures,
            bodies,
            by_identity,
        } = self;
        f.debug_struct("CheckedFunctions")
            .field("signatures", &signatures)
            .field("bodies", &With(bodies, table))
            .field(
                "by_identity",
                &by_identity
                    .iter()
                    .map(|(key, value)| (NodeKeyDebug(key, table), value))
                    .collect::<Vec<_>>(),
            )
            .finish()
    }
}

impl std::fmt::Debug for CheckedFunctions {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl CheckedFunctions {
    fn new(functions: Vec<(Signature, CheckedFunction)>) -> Self {
        let mut by_identity = BTreeMap::new();
        for (position, (_, function)) in functions.iter().enumerate() {
            by_identity
                .entry(function.identity.clone())
                .or_insert(position);
        }
        let (signatures, bodies): (Vec<_>, Vec<_>) = functions.into_iter().unzip();
        Self {
            signatures: Signatures::new(signatures),
            bodies,
            by_identity,
        }
    }

    fn get(&self, index: usize) -> Option<(&Signature, &CheckedFunction)> {
        Some((
            self.signatures.as_slice().get(index)?,
            self.bodies.get(index)?,
        ))
    }

    /// The first function named `name`.
    fn named(&self, name: &str) -> Option<(&Signature, &CheckedFunction)> {
        self.get(self.signatures.position(name)?)
    }

    /// The first function with this identity.
    fn with_identity(
        &self,
        identity: filament_exact::NodeKey,
    ) -> Option<(&Signature, &CheckedFunction)> {
        self.get(*self.by_identity.get(&identity)?)
    }
}

fn function_state<'a>(
    (signature, function): (&'a Signature, &'a CheckedFunction),
) -> FunctionState<'a> {
    FunctionState {
        name: &signature.name,
        parameters: &signature.parameters,
        body: function.body.root(),
        slots: function.slots,
        formed_units: &function.formed_units,
    }
}

#[implements("FR-400-AC-2")]
fn evaluator_functions(
    functions: &CheckedFunctions,
) -> filament_checked::model::function::CheckedFunctions {
    use filament_checked::construct;

    let functions = functions
        .signatures
        .as_slice()
        .iter()
        .zip(&functions.bodies)
        .map(|(signature, function)| {
            let importable = signature
                .parameters
                .iter()
                .map(|(_, parameter)| parameter)
                .chain([&signature.result])
                .all(family::is_package_independent);
            construct::checked_function(
                function.identity.clone(),
                signature.name.clone(),
                signature.parameters.clone(),
                signature.result.clone(),
                function.body.evaluator_view().clone(),
                function.slots,
                construct::formed_units(function.formed_units.as_slice().to_vec()),
                signature.callable_by_name,
                importable,
            )
        })
        .collect();
    construct::checked_functions(functions)
}

#[implements("FR-400-AC-2")]
fn evaluator_dispatch_tables(
    tables: &[DispatchTable],
) -> Vec<filament_checked::model::dispatch::DispatchTable> {
    use filament_checked::construct;

    tables
        .iter()
        .map(|table| {
            let entries = table
                .entries()
                .iter()
                .map(|(receiver, candidate)| {
                    (
                        receiver.clone(),
                        construct::dispatch_candidate(
                            candidate.body,
                            candidate.precondition,
                            candidate.precondition_clauses.clone(),
                        ),
                    )
                })
                .collect();
            construct::dispatch_table(entries, table.candidate_count())
        })
        .collect()
}

/// The kind of one resolved declaration reference retained by S3.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum CheckedDependencyKind {
    /// A function or predicate invocation in an expression.
    PredicateCall,
    /// An attempt's reference to a state precondition or postcondition.
    OperationContract,
    /// A protocol's reference to a temporal obligation.
    TemporalObligation,
}

/// The typed syntax site of one resolved declaration reference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CheckedDependencySite {
    /// Expression location from the checked unit's source tree.
    Expression(Location),
    /// The authored `contracts [...]` name span.
    OperationContract(fsl_foundation::Span),
    /// The authored `requires temporal` name span.
    TemporalRequirement(fsl_foundation::Span),
}

/// One S3-resolved native declaration reference.
///
/// Package-local contract and temporal references retain their referring
/// declaration and target identity. An imported predicate call also retains
/// the exact library identity; the resolved library closure is exposed
/// separately by `CheckedPackage`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedDependencyReference {
    /// The source document that owns this occurrence.
    pub source: fsl_foundation::source::provenance::RawSourceRef,
    /// The declaration that contains this occurrence.
    pub referring_declaration: String,
    /// Which native declaration kind the occurrence requires.
    pub kind: CheckedDependencyKind,
    /// Its typed source occurrence.
    pub site: CheckedDependencySite,
    /// The name as authored at this occurrence.
    pub name: String,
    /// The exact checked target identity.
    pub target: filament_exact::NodeKey,
    /// The resolved library identity for an imported predicate, if any.
    pub library: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum PendingDependencyTarget {
    LocalFunction(usize),
    Imported {
        library: String,
        target: filament_exact::NodeKey,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PendingDependencyReference {
    pub(crate) name: String,
    pub(crate) site: Location,
    pub(crate) target: PendingDependencyTarget,
}

/// A [`FslCheckedGraph`]'s occurrences by location, each location's in
/// [`FslCheckedGraph::occurrences`] order.
type OccurrencesByLocation =
    HashMap<Location, Vec<(filament_exact::NodeKey, filament_exact::Origin)>>;

/// `occurrences` by location.
fn occurrences_by_location(occurrences: &family::OccurrenceMap<Location>) -> OccurrencesByLocation {
    let mut index = OccurrencesByLocation::new();
    for (key, origin, at) in occurrences.iter() {
        index.entry(at.clone()).or_default().push((key, origin));
    }
    index
}

/// Retain producer facts at the same canonical sites as their expression
/// occurrences. Canonical duplicate ends share the first retained fact.
#[implements("FR-1048-AC-1", "FR-1048-AC-8")]
fn relocate_application_rows<T>(
    rows: BTreeMap<(filament_exact::NodeKey, Location), T>,
    relocate: impl Fn(&Location) -> Option<Location>,
) -> BTreeMap<(filament_exact::NodeKey, Location), T> {
    let mut relocated = BTreeMap::new();
    for ((node, location), fact) in rows {
        let location = relocate(&location).unwrap_or(location);
        relocated.entry((node, location)).or_insert(fact);
    }
    relocated
}

/// S3's stage output (ADR-013 T-1): a package whose every function is
/// admitted. Its constructor and every field are private to this module
/// (ADR-011 §4): `package`'s S4 link step (which builds the *different*
/// canonical `CheckedPackage`, layer-4 `package`) reaches this state only
/// through the accessor methods below, never through a private field or a
/// conversion function (R-10).
///
/// TC-244 row 1 (FR-087-AC-2): an unchecked `ParsedSource` never becomes a
/// `FslCheckedGraph` by any path other than [`PackageDeclarations::check`] --
/// in particular, not by naming this struct's private fields directly from
/// outside `check`:
/// ```compile_fail,E0451
/// use fsl_semantics::CheckedGraph;
/// let forged = CheckedGraph { graph_identity: todo!() };
/// ```
/// Its pair must compile, so a rename or a move of the FSL graph breaks
/// the build rather than making the block above fail for another reason
/// (stable rustdoc does not check the error code):
/// ```no_run
/// use fsl_semantics::CheckedGraph;
/// fn holds(graph: CheckedGraph) -> CheckedGraph {
///     graph
/// }
/// ```
///
/// filament:canonical
#[derive(Clone)]
pub struct FslCheckedGraph {
    use_captures: std::sync::Arc<lowering::use_capture::Captures>,
    /// Process-local identity shared with standalone expressions checked
    /// against this graph. It is never serialized or used as package identity.
    graph_identity: CheckedGraphIdentity,
    /// FR-001: the checked unit's `RawSourceRef`, for the lock's `sources`
    /// entry.
    source: fsl_foundation::source::provenance::RawSourceRef,
    /// FR-530: header profile selections resolved by declaration-level `using`
    /// aliases, including component composition profiles.
    profile_selections: Vec<fsl_foundation::selection::AuthoredProfileSelection>,
    sources: Vec<fsl_foundation::source::provenance::RawSourceRef>,
    /// Per-declaration source references for a multi-unit checked package.
    source_owners: BTreeMap<String, fsl_foundation::source::provenance::RawSourceRef>,
    function_sources: BTreeMap<usize, Option<fsl_foundation::source::provenance::RawSourceRef>>,
    /// The package manifest's top-level name, the `package` of every
    /// structural node id the graph's nodes carry.
    package_name: String,
    scope: Scope,
    evaluator_scope: filament_checked::model::scope::CheckedScopeView,
    /// Every compound unit retained from this check stage for later checked
    /// subexpression evaluation and standalone clause checking.
    evaluation_units: FormedUnits,
    functions: std::sync::Arc<CheckedFunctions>,
    evaluator_functions: filament_checked::model::function::CheckedFunctions,
    dispatch_tables: Vec<DispatchTable>,
    evaluator_dispatch_tables: Vec<filament_checked::model::dispatch::DispatchTable>,
    /// FR-062-AC-2/FR-065-AC-3: the occurrence-keyed source map (identity,
    /// role, ordinal) -> source [`Location`], for every function
    /// declaration and function-application occurrence this package
    /// checked.
    occurrences: family::OccurrenceMap<Location>,
    /// [`Self::occurrences`] by location, in that order, indexed once every
    /// occurrence is recorded: an evaluation reads the occurrence of each
    /// comparison it reports by its location (ADR-013 O-07).
    occurrences_by_location: OccurrencesByLocation,
    parameter_spans:
        BTreeMap<(filament_exact::NodeKey, filament_exact::Origin), fsl_foundation::Span>,
    /// ADR-012 §13.5, ADR-011 E7: this package's requirement records, one
    /// per claim site, keyed by the site's occurrence key. Read through
    /// [`Self::requirements`], the candidate step's own input
    /// (`fsl-route`), not dropped after `check`.
    requirements: claims::RequirementMap,
    /// ADR-013 O-04/FR-088-AC-2: the model correspondence this package's own
    /// checking recorded, read only through [`Self::resolve_declaration`] --
    /// a node-id-keyed accessor, never a name-keyed one (R-06). FR-094:
    /// `check` is its only writer; it holds exactly one entry per model
    /// declaration node lowering keyed.
    model_correspondence: identity::ModelCorrespondence,
    /// ADR-013 O-14/C-26 (PR #300 review finding 1): every admitted
    /// composite and enum type declaration this package's `TypeEnvironment`
    /// and `enums` carried, converted once at `check` into a real
    /// [`identity::CheckedTypeNode`] and keyed by its own checked node id --
    /// read only through [`Self::checked_type_node`], node-id-keyed like
    /// every other accessor here (R-06).
    type_nodes: BTreeMap<filament_exact::NodeKey, identity::CheckedTypeNode>,
    /// FR-092/FR-093: every lowered, keyed node of this
    /// package's functions.
    semantic_graph: lowering::SemanticGraph,
    /// FR-952: the mode each function (by declaration index) was checked
    /// under (FR-495). A declared clause function (`invariant`,
    /// `precondition`) is always checked under `Linked`; a function body,
    /// an operation `body` clause function included, under the requested mode.
    function_check_modes: BTreeMap<usize, CheckMode>,
    /// Producer-retained expression identities, owned by this graph rather
    /// than written into its borrowed checked bodies.
    checked_node_keys: std::sync::Arc<BTreeMap<usize, lowering::CheckedNodeKeys>>,
    /// Cross-declaration reference occurrences, captured at their S3
    /// resolution sites and sorted by source position.
    dependency_references: Vec<CheckedDependencyReference>,
    /// FSL-owned equality producer facts retained by keyed equality
    /// application occurrences. The wire encoder remains an IR-owned
    /// follow-up.
    equality_producer_data: BTreeMap<
        (
            filament_exact::NodeKey,
            filament_semantic_value::location::ExpressionLocation,
        ),
        ir::EqualityProducerData,
    >,
    /// Exact FSL identity witnesses retained for equality occurrences.
    equality_producer_identities: BTreeMap<
        (
            filament_exact::NodeKey,
            filament_semantic_value::location::ExpressionLocation,
        ),
        ir::EqualityProducerIdentity,
    >,
    /// Linked dispatch decisions keyed by the exact application and source occurrence.
    dispatch_producer_decisions: BTreeMap<
        (
            filament_exact::NodeKey,
            filament_semantic_value::location::ExpressionLocation,
        ),
        ir::DispatchProducerDecision,
    >,
    /// NFR-011: the ceilings this package was checked under.
    effective_limits: CheckingLimits,
    /// FR-096: each function's form spans, by declaration index, so a
    /// `Location` resolves to a region of the checked unit.
    form_spans: Vec<Option<fsl_forms::DeclarationSpans>>,
    /// FR-096: the span of each declared type's name read from the unit, by
    /// its declared name, so an `Origin::TypeDeclaration` resolves.
    type_spans: BTreeMap<String, fsl_foundation::Span>,
    /// FR-096, FR-337: the expression spans of each declaration site an
    /// `Origin::TypeDeclaration` site name locates, by that name.
    site_spans: BTreeMap<String, fsl_forms::ExpressionSpans>,
    /// FR-096, FR-302: the declaration each function synthesized for
    /// dispatch without form spans was derived from, by function index.
    synthesized_spans: BTreeMap<usize, fsl_foundation::Span>,
    /// FR-569: the span each source clause function's `declaration`
    /// occurrence is at, by function index.
    clause_declaration_spans: BTreeMap<
        usize,
        (
            fsl_foundation::Span,
            Option<fsl_foundation::source::provenance::RawSourceRef>,
        ),
    >,
    /// FR-096-AC-1: the embedding map the spans resolve through, if any.
    embedding: Option<std::sync::Arc<fsl_foundation::source_map::SourceMap>>,
    /// ADR-011 §2.4 `model_selections`: each admitted domain package's
    /// selection, ascending by identity.
    model_selections: Vec<DomainPackageRef>,
    /// FR-081/FR-400: retain the effective views formed for the selected
    /// model aliases so package emission uses admitted facts directly.
    selected_views: BTreeMap<String, crate::model::normalize::EffectiveView>,
    /// Exact identity rows issued by model intake for the same selected
    /// documents, carried to the package's IR projection boundary.
    selected_exact_identity_rows: (
        Vec<filament_contract_model::SelectedExactDeclarationRow>,
        Vec<filament_contract_model::SelectedExactFieldRow>,
    ),
    /// Selected tuple declaration rows retained from model intake.
    selected_tuple_declaration_rows: Vec<filament_contract_model::SelectedTupleDeclarationRow>,
    /// FR-496: the complete operation frame lift for each selected model
    /// operation. `None` means there are no rows or the producer could not
    /// form a complete carrier; empty effects remain rows when an operation exists.
    operation_effects: Option<Vec<filament_contract_model::CheckedOperationEffectRow>>,
    /// FR-576: the body of each operation FR-496 keys, on the same key.
    /// `None` when there are no rows or a complete projection could not be
    /// formed.
    operation_bodies: Option<Vec<CheckedOperationBody>>,
    /// FR-390: each checked population's exact declaration and effective
    /// member types, indexed by its canonical checked node.
    protocol_population_types: BTreeMap<
        filament_exact::NodeKey,
        (
            filament_checked::key::DeclarationKey,
            Vec<filament_exact::EffectiveId>,
        ),
    >,
    /// FSpec FR-322: the `model_root` key of each selection, in the same order.
    model_roots: Vec<filament_exact::NodeKey>,
    /// The selected model declaration location that owns each `model_root`.
    model_root_locations: Vec<Location>,
    /// FR-110: the header-selectable layers the unit's header profiles
    /// resolve to, ascending.
    header_layers: Vec<crate::value::layer::HeaderLayer>,
    /// Whether the checked source selected FR-1052's certified assurance profile.
    assurance_profile_selected: bool,
    /// The synthetic domain packages the unit's `object` declarations build
    /// (FR-569), which view admission normalizes in place of a document.
    source_packages: Vec<crate::model::domain_package::DomainPackage>,
    /// Authored identity-field names for each checked source object type,
    /// keyed by the source model's declaration key.
    source_object_identity_fields: BTreeMap<filament_checked::key::DeclarationKey, Vec<String>>,
    /// FR-110 "Extension selection": the extension definitions the unit
    /// selects, ascending by `(authority, identity)`.
    extension_selections: Vec<filament_semantic_value::selection::DefinitionRef>,
    /// The selected extensions' definitions as IR's reader holds them, in
    /// the order of `extension_selections`.
    extension_definitions: Vec<filament_contract_model::CheckedExtensionDefinition>,
    /// FR-230: checked time sources, in source declaration order.
    time_sources: Vec<ModelTimeSource>,
    /// FR-230/FR-251: exact checked time-unit scales used for timed clauses.
    time_units: time_units::TimeUnits,
    /// FR-104: every checked state clause, in declaration order.
    state_clauses: std::sync::Arc<Vec<CheckedStateClause>>,
    /// FR-103/FR-702: checked model operation contracts, retained for the
    /// operation run that evaluates their invocation.
    operation_clauses: std::sync::Arc<Vec<operation_clause::CheckedOperationClause>>,
    /// FR-366: every checked type-level invariant, in declaration order of
    /// the selected models and their clauses.
    type_invariants: std::sync::Arc<Vec<CheckedTypeInvariant>>,
    /// FR-400: source-free type-invariant values consumed by evaluators.
    evaluator_type_invariants:
        std::sync::Arc<Vec<filament_checked::model::type_invariant::CheckedTypeInvariant>>,
    /// FR-124: the intended terminal states of each selected model, by
    /// alias.
    terminals: std::sync::Arc<Vec<CheckedTerminal>>,
    /// FR-230: the checked timed model of each time source, in time-source
    /// order.
    timed_models: std::sync::Arc<Vec<TimedModel>>,
    /// FR-367 "Member entries": the authored members of each source record,
    /// tuple and union that holds a clock directly.
    source_clock_members: BTreeMap<filament_exact::NodeKey, SourceClockMembers>,
    /// FR-569: each data parameter of each source object operation, by the
    /// object's node, the operation name and the parameter name: its
    /// type's node.
    source_parameter_nodes:
        BTreeMap<(filament_exact::NodeKey, String, String), filament_exact::NodeKey>,
    clock_declaration_table: crate::model::clock_reference::normalization::ClockDeclarationTable,
    /// FR-135 to FR-137: every checked refinement, in declaration order.
    refinements: std::sync::Arc<Vec<CheckedRefinement>>,
    /// FR-304: the unit's `abstraction` declarations, in declaration order,
    /// checked into [`Self::abstraction`].
    abstractions: Vec<fsl_forms::AbstractionDeclarationForm>,
    /// FR-304: what each `model` alias exports, for the names an
    /// `abstraction` declaration writes.
    model_names: PackageTable<abstraction::ModelNames>,
    /// FR-304: the relation the `abstraction` declarations check to, when
    /// the unit holds any.
    abstraction: Option<CheckedAbstractionRelation>,
    /// FSpec FR-490: the unit's `guarantee` declarations, in declaration
    /// order, checked into [`Self::guarantees`].
    guarantee_forms: Vec<fsl_forms::GuaranteeDeclarationForm>,
    /// FSpec FR-490: the checked `guarantee` declarations, in declaration
    /// order.
    guarantees: Vec<guarantee::CheckedImplementationGuarantee>,
    /// FSpec FR-491: the unit's `compose` declarations, in declaration
    /// order, checked into [`Self::compositions`].
    composition_forms: Vec<fsl_forms::CompositionDeclarationForm>,
    /// FSpec FR-491: the checked `compose` declarations, in declaration
    /// order.
    compositions: Vec<composition::CheckedComposition>,
    /// FR-753: S3-checked verification plans retained for S4 emission.
    verification_plans: Vec<fsl_forms::VerificationPlanForm>,
    /// FR-192: domain declaration keys resolved while S3 still has the
    /// authored plan references and the admitted model declaration table.
    verification_plan_domain_keys: Vec<Vec<Option<filament_checked::key::DeclarationKey>>>,
    /// FSpec FR-490: the model alias of each temporal clause's subject, by
    /// the clause's name.
    temporal_subject_aliases: BTreeMap<String, String>,
    /// FSpec FR-490: the names of the unit's `predicate` declarations.
    predicate_names: std::collections::BTreeSet<String>,
    /// FR-113: every checked protocol declaration, in declaration order.
    protocols: Vec<CheckedProtocol>,
    /// FR-383: the unit's protocol names in authored declaration order,
    /// including declarations that have a scoped refusal.
    protocol_order: Vec<String>,
    /// FR-383: protocol declarations refused by their own checks while
    /// independent declarations continued through checking.
    protocol_refusals: Vec<ProtocolCheckRefusal>,
    /// Unit-level state-clause refusals retained by the protocol continuation
    /// path so independent protocols can still be emitted.
    unit_refusals: Vec<SemanticCheckRefusal>,
    /// The source region of the first of `unit_refusals`, once a caller has
    /// resolved it ([`FslCheckedGraph::with_unit_refusals`]).
    unit_refusal_region: Option<SourceRegion>,
    /// Checked protocol classes retained for importing refinements (FR-147).
    protocol_classes: BTreeMap<String, refinement::ImportedProtocolClasses>,
    /// FR-390: emitted protocol node keys mapped back to their one S3
    /// checked protocol declaration and slot rows.
    protocol_node_keys: BTreeMap<String, CheckedProtocolNodeKeys>,
    /// FR-337: every emitted temporal clause, in declaration order.
    temporal_clauses: Vec<TemporalClauseNode>,
    /// FR-488: every emitted hyper clause over `behaviours`, in declaration
    /// order, each carrying its `claim` occurrence.
    hyper_nodes: Vec<hyper_clause::CheckedHyperClause>,
    /// FR-898: every emitted finite trace-set hyper clause, in declaration
    /// order, each carrying its `claim` occurrence.
    finite_hyper_nodes: Vec<hyper_clause::CheckedFiniteHyperClause>,
    /// FR-180: every checked model relation emitted as a step-relation claim.
    step_relations: Vec<hyper_clause::CheckedModelRelation>,
    /// Each step relation's lowering before its implementation references
    /// are written, aligned with [`Self::step_relations`], so another
    /// abstraction relation can be bound.
    step_relation_lowerings: Vec<lowering::LoweredStepRelation>,
    /// FR-165: every checked state-graph claim, in declaration order.
    state_graph_claims: std::sync::Arc<Vec<CheckedStateGraphClaim>>,
    /// FR-1036: source names and declaration spans for emitted synthesis claims.
    synthesis_claims: Vec<CheckedSynthesisClaim>,
    /// FR-754: checked synthesis expressions retained for the bounded runner.
    syntheses: Vec<CheckedSynthesis>,
    /// FSpec FR-819: checked hybrid plan declarations, kept outside the
    /// finite-value synthesis request contract.
    hybrid_syntheses: Vec<CheckedHybridSynthesis>,
    /// FR-447: every checked hybrid model, in declaration order.
    hybrid_models: Vec<CheckedHybridModel>,
    /// FR-447: every checked hybrid claim, in declaration order.
    hybrid_claims: Vec<CheckedHybridClaim>,
    /// FSpec FR-322-AC-344: the node, `claim` occurrence and declared name of
    /// each checked hybrid claim, in declaration order.
    hybrid_claim_sites: Vec<ClauseSite>,
    /// FR-185: every checked random parameter, reward and workload.
    probabilistic: std::sync::Arc<CheckedProbabilisticModel>,
    /// FR-400: source-free probabilistic evaluator records. Source records
    /// above remain on the graph for claim regions and reward locations.
    evaluator_probabilistic: filament_checked::model::probabilistic::CheckedProbabilisticModel,
    /// FSL FR-246: every checked task set and the claims over them.
    task_sets: CheckedTaskSets,
    /// FR-400: the source-free task records consumed by the evaluator. The
    /// source checker records above remain for source locations and rulings.
    evaluator_task_sets: filament_checked::model::task::CheckedTaskSets,
    /// FR-115: every operation a state clause or attempt names, with its
    /// frame node, one per (declaring type, operation name).
    operation_frames: Vec<CheckedOperationFrame>,
    /// Each `model` alias's object types, by artifact id: the table
    /// [`Self::field_domain`] resolves a field selection's alias and type in.
    model_objects: ModelTypeTable,
    /// FR-115, FR-121: each `model` alias's operation owners (object types,
    /// processes and state machines), by artifact id: the table
    /// [`Self::resolve_operation`] resolves an operation selection's alias
    /// and owner in.
    model_owners: ModelTypeTable,
    /// FR-116, FR-121: each `model` alias's top-level declarations that are
    /// not operation owners, by artifact id: the nodes that cannot declare
    /// operations a frame names.
    model_non_owners: PackageTable<std::collections::BTreeSet<Identifier>>,
    /// FR-115: every admitted operation owner's effective identity, by its
    /// declaration key.
    owner_types: BTreeMap<filament_checked::key::DeclarationKey, filament_exact::EffectiveId>,
    /// FR-115: every admitted object type's effective identity, by its
    /// declaration key.
    object_types: BTreeMap<filament_checked::key::DeclarationKey, filament_exact::EffectiveId>,
    /// ADR-012 §15.4: every admitted object type or operation owner's model
    /// node key, by declaration key -- keyed from the declaration whether or
    /// not this package's lowering minted the node, so requirement rows can
    /// name state-machine and process owners as well as object types.
    object_nodes: BTreeMap<filament_checked::key::DeclarationKey, filament_exact::NodeKey>,
    /// ADR-012 §15.7: each `model` alias's population declarations, by
    /// artifact id, each with its canonical member type and ordinal, as
    /// [`AdmittedModel::population_domains`] orders them: the table
    /// [`Self::population_domain`] resolves a population in.
    model_populations: PackageTable<BTreeMap<Identifier, state_clause::PopulationDomain>>,
    /// FR-380: every `bound` declaration, ascending by label.
    population_bounds: Vec<CheckedPopulationBound>,
    /// FR-304: every admitted population's declaration key, with its
    /// population domain.
    population_keys:
        BTreeMap<filament_checked::key::DeclarationKey, state_clause::PopulationDomain>,
    /// FR-304: the key of every declaration of every admitted domain
    /// package, of any kind, so a binding keyed by a declaration of the wrong
    /// kind refuses as malformed rather than missing.
    declaration_keys: std::collections::BTreeSet<filament_checked::key::DeclarationKey>,
    /// FR-096: each protocol's own attempts' declared name spans,
    /// index-aligned with `protocols`, so an `Origin::ProtocolAttempt`
    /// resolves.
    attempt_spans: Vec<Vec<Option<fsl_foundation::Span>>>,
}

/// Opaque identity of one checked graph instance, not its package name or
/// source document identity.
#[derive(Clone, Debug)]
struct CheckedGraphIdentity(std::sync::Arc<()>);

impl CheckedGraphIdentity {
    fn fresh() -> Self {
        Self(std::sync::Arc::new(()))
    }

    fn matches(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0)
    }
}

/// Debug writes every node key under one [`scoped`] table, so each node of
/// the package is written once however many collections hold it, and the
/// output is linear in the package. The fields are destructured by name, so a
/// field added to the struct without a line here does not compile.
impl DebugWith for FslCheckedGraph {
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, table: &DebugTable) -> fmt::Result {
        let FslCheckedGraph {
            use_captures: _,
            graph_identity: _,
            source,
            profile_selections: _,
            sources,
            source_owners,
            function_sources,
            package_name,
            scope,
            evaluator_scope,
            evaluation_units,
            functions,
            evaluator_functions,
            dispatch_tables,
            evaluator_dispatch_tables,
            occurrences,
            occurrences_by_location: _,
            parameter_spans,
            requirements,
            model_correspondence,
            type_nodes,
            function_check_modes,
            semantic_graph,
            checked_node_keys: _,
            dependency_references,
            equality_producer_data,
            equality_producer_identities,
            dispatch_producer_decisions,
            effective_limits,
            form_spans,
            type_spans,
            site_spans,
            synthesized_spans,
            clause_declaration_spans,
            embedding,
            model_selections,
            selected_views,
            selected_exact_identity_rows,
            selected_tuple_declaration_rows,
            operation_effects,
            operation_bodies,
            protocol_population_types,
            model_roots,
            model_root_locations,
            header_layers,
            assurance_profile_selected,
            source_packages,
            source_object_identity_fields,
            extension_selections,
            extension_definitions,
            time_sources,
            time_units,
            state_clauses,
            operation_clauses,
            type_invariants,
            evaluator_type_invariants,
            terminals,
            timed_models,
            source_clock_members,
            source_parameter_nodes,
            clock_declaration_table,
            refinements,
            abstractions,
            model_names,
            abstraction,
            guarantee_forms,
            guarantees,
            composition_forms,
            compositions,
            verification_plans,
            verification_plan_domain_keys,
            temporal_subject_aliases,
            predicate_names,
            protocols,
            protocol_order,
            protocol_refusals,
            unit_refusals,
            unit_refusal_region,
            protocol_classes,
            protocol_node_keys,
            temporal_clauses,
            hyper_nodes,
            finite_hyper_nodes,
            step_relations,
            step_relation_lowerings: _,
            state_graph_claims,
            synthesis_claims,
            syntheses,
            hybrid_syntheses,
            hybrid_models,
            hybrid_claims,
            hybrid_claim_sites,
            probabilistic,
            evaluator_probabilistic: _,
            task_sets,
            evaluator_task_sets,
            operation_frames,
            model_objects,
            model_owners,
            model_non_owners,
            owner_types,
            object_types,
            object_nodes,
            model_populations,
            population_bounds,
            population_keys,
            declaration_keys,
            attempt_spans,
        } = self;
        f.debug_struct("CheckedGraph")
            .field("source", &source)
            .field("sources", &sources)
            .field("source_owners", &source_owners)
            .field("function_sources", &function_sources)
            .field("package_name", &package_name)
            .field("scope", &With(scope, table))
            .field("evaluator_scope", &evaluator_scope)
            .field("evaluation_units", &evaluation_units)
            .field("functions", &With(functions, table))
            .field("evaluator_functions", &evaluator_functions)
            .field("dispatch_tables", &dispatch_tables)
            .field("evaluator_dispatch_tables", &evaluator_dispatch_tables)
            .field("occurrences", &With(occurrences, table))
            .field(
                "parameter_spans",
                &parameter_spans
                    .iter()
                    .map(|((node, origin), span)| ((NodeKeyDebug(node, table), origin), span))
                    .collect::<Vec<_>>(),
            )
            .field("requirements", &With(requirements, table))
            .field("model_correspondence", &With(model_correspondence, table))
            .field("type_nodes", &NodeValueMap(type_nodes.iter(), table))
            .field("semantic_graph", &With(semantic_graph, table))
            .field("function_check_modes", &function_check_modes)
            .field(
                "dependency_references",
                &dependency_references
                    .iter()
                    .map(|reference| {
                        (
                            &reference.referring_declaration,
                            reference.kind,
                            &reference.site,
                            &reference.name,
                            NodeKeyDebug(&reference.target, table),
                            &reference.library,
                        )
                    })
                    .collect::<Vec<_>>(),
            )
            .field(
                "equality_producer_data",
                &equality_producer_data
                    .iter()
                    .map(|((node, location), data)| ((NodeKeyDebug(node, table), location), data))
                    .collect::<Vec<_>>(),
            )
            .field("equality_producer_identities", equality_producer_identities)
            .field("dispatch_producer_decisions", dispatch_producer_decisions)
            .field("effective_limits", &effective_limits)
            .field("form_spans", &form_spans)
            .field("type_spans", &type_spans)
            .field("site_spans", &site_spans)
            .field("synthesized_spans", &synthesized_spans)
            .field("clause_declaration_spans", &clause_declaration_spans)
            .field("embedding", &embedding)
            .field("model_selections", &model_selections)
            .field("selected_views", &selected_views)
            .field(
                "selected_exact_identity_rows",
                &selected_exact_identity_rows,
            )
            .field(
                "selected_tuple_declaration_rows",
                &selected_tuple_declaration_rows,
            )
            .field("operation_effects", &operation_effects)
            .field("operation_bodies", &operation_bodies)
            .field(
                "protocol_population_types",
                &NodeMap(protocol_population_types.iter(), table),
            )
            .field("model_roots", &NodeList(model_roots.iter(), table))
            .field("model_root_locations", model_root_locations)
            .field("header_layers", &header_layers)
            .field("assurance_profile_selected", &assurance_profile_selected)
            .field("source_packages", &source_packages)
            .field(
                "source_object_identity_fields",
                &source_object_identity_fields,
            )
            .field("extension_selections", &extension_selections)
            .field("extension_definitions", &extension_definitions)
            .field("time_sources", &Seq(time_sources, table))
            .field("time_units", &With(time_units, table))
            .field("state_clauses", &Seq(state_clauses, table))
            .field("operation_clauses", &Seq(operation_clauses, table))
            .field("type_invariants", &With(type_invariants, table))
            .field("evaluator_type_invariants", &evaluator_type_invariants)
            .field("terminals", &terminals)
            .field("timed_models", &Seq(timed_models, table))
            .field("source_parameter_nodes", &source_parameter_nodes.len())
            .field(
                "source_clock_members",
                &source_clock_members
                    .keys()
                    .map(|key| NodeKeyDebug(key, table))
                    .collect::<Vec<_>>(),
            )
            .field("clock_declaration_table", clock_declaration_table)
            .field("refinements", &Seq(refinements, table))
            .field("abstractions", &abstractions)
            .field("model_names", &model_names)
            .field("abstraction", &Maybe(abstraction, table))
            .field("guarantee_forms", &guarantee_forms)
            .field("guarantees", &guarantees)
            .field("composition_forms", &composition_forms)
            .field("compositions", &compositions)
            .field("verification_plans", &verification_plans)
            .field(
                "verification_plan_domain_keys",
                &verification_plan_domain_keys,
            )
            .field("temporal_subject_aliases", &temporal_subject_aliases)
            .field("predicate_names", &predicate_names)
            .field("protocols", &Seq(protocols, table))
            .field("protocol_order", protocol_order)
            .field("protocol_refusals", protocol_refusals)
            .field("unit_refusals", unit_refusals)
            .field("unit_refusal_region", unit_refusal_region)
            .field(
                "protocol_classes",
                &ValueMap(protocol_classes.iter(), table),
            )
            .field(
                "protocol_node_keys",
                &ValueMap(protocol_node_keys.iter(), table),
            )
            .field("temporal_clauses", &Seq(temporal_clauses, table))
            .field("hyper_nodes", &hyper_nodes)
            .field("finite_hyper_nodes", &finite_hyper_nodes)
            .field("step_relations", &Seq(step_relations, table))
            .field("state_graph_claims", &state_graph_claims)
            .field("synthesis_claims", &synthesis_claims)
            .field("syntheses", &syntheses)
            .field("hybrid_syntheses", &hybrid_syntheses)
            .field("hybrid_models", &hybrid_models)
            .field("hybrid_claims", &hybrid_claims)
            .field("hybrid_claim_sites", &hybrid_claim_sites)
            .field("probabilistic", &probabilistic)
            .field(
                "evaluator_probabilistic",
                &"<source-free evaluator projection>",
            )
            .field("task_sets", &With(task_sets, table))
            .field("evaluator_task_sets", &evaluator_task_sets)
            .field("operation_frames", &Seq(operation_frames, table))
            .field("model_objects", &model_objects)
            .field("model_owners", &model_owners)
            .field("model_non_owners", &model_non_owners)
            .field("owner_types", &owner_types)
            .field("object_types", &object_types)
            .field(
                "object_nodes",
                &object_nodes
                    .iter()
                    .map(|(declaration, node)| (declaration, NodeKeyDebug(node, table)))
                    .collect::<Vec<_>>(),
            )
            .field("model_populations", &model_populations)
            .field("population_bounds", &population_bounds)
            .field("population_keys", &population_keys)
            .field("declaration_keys", &declaration_keys)
            .field("attempt_spans", &attempt_spans)
            .finish()
    }
}

impl fmt::Debug for FslCheckedGraph {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        scoped(f, self)
    }
}

/// One emitted temporal clause (FR-337 "Outputs"): the checked clause, its
/// `temporal`/`temporal_clause` node, the `claim` occurrence of this
/// declaration and its `over` parameter's node. Two structurally equal
/// declarations share one node and differ in their `claim` occurrence.
#[derive(Clone, PartialEq)]
pub struct TemporalClauseNode {
    clause: CheckedTemporalClause,
    identity: filament_exact::NodeKey,
    claim: filament_exact::Origin,
    over: filament_exact::NodeKey,
    /// The producer-assigned identity of every formula arena node.
    formula_nodes: Vec<filament_exact::NodeKey>,
    /// Each `holds` atom's checked condition and its slot count, by the
    /// atom's formula node index.
    conditions: BTreeMap<usize, (ir::CheckedBody, usize)>,
    /// Each aggregate atom's checked expressions and slot counts.
    aggregates: BTreeMap<usize, CheckedAggregateConditions>,
    /// An `on each ... when (g)` activation's checked guard and its slot
    /// count.
    guard: Option<(ir::CheckedBody, usize)>,
    /// Each capture's checked initializer and its slot count, in source
    /// order.
    captures: Vec<(ir::CheckedBody, usize)>,
}

#[derive(Clone, Debug, PartialEq)]
struct CheckedAggregateConditions {
    value: Option<(ir::CheckedBody, usize)>,
    filter: Option<(ir::CheckedBody, usize)>,
    predicate: Option<(ir::CheckedBody, usize)>,
    threshold: (ir::CheckedBody, usize),
}

/// Borrowed checked expressions of one temporal aggregate.
#[derive(Clone, Copy)]
pub struct CheckedAggregateConditionsRef<'a> {
    /// Numeric value expression, when the aggregate has one.
    pub value: Option<(CheckedNode<'a>, usize)>,
    /// Optional window filter.
    pub filter: Option<(CheckedNode<'a>, usize)>,
    /// Fraction predicate, when applicable.
    pub predicate: Option<(CheckedNode<'a>, usize)>,
    /// Comparison threshold expression.
    pub threshold: (CheckedNode<'a>, usize),
}

impl DebugWith for TemporalClauseNode {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            clause,
            identity,
            claim,
            over,
            formula_nodes: _,
            conditions,
            aggregates,
            guard,
            captures,
        } = self;
        f.debug_struct("TemporalClauseNode")
            .field("clause", &With(clause, table))
            .field("identity", &NodeKeyDebug(identity, table))
            .field("claim", &claim)
            .field("over", &NodeKeyDebug(over, table))
            .field("conditions", &conditions)
            .field("aggregates", &aggregates)
            .field("guard", &guard)
            .field("captures", &captures)
            .finish()
    }
}

impl std::fmt::Debug for TemporalClauseNode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// A clause node with the `claim` occurrence one source declaration of it
/// owns and the name that declaration wrote.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseSite {
    /// The clause's node.
    pub identity: filament_exact::NodeKey,
    /// The declaration's `claim` occurrence of the node.
    pub claim: filament_exact::Origin,
    /// The declared clause name.
    pub name: String,
    /// The span of the whole declaration (FSpec FR-322 "Clause declaration
    /// regions").
    pub span: fsl_foundation::Span,
}

impl TemporalClauseNode {
    /// The producer-assigned key of a formula node. Distinct source uses of
    /// equal checked atoms share this key even when their spans differ.
    pub fn formula_node_key(&self, atom: FormulaNodeId) -> Option<&filament_exact::NodeKey> {
        self.formula_nodes.get(atom.index())
    }
    /// The checked clause.
    pub fn clause(&self) -> &CheckedTemporalClause {
        &self.clause
    }

    /// The clause's `temporal`/`temporal_clause` node.
    pub fn identity(&self) -> filament_exact::NodeKey {
        self.identity.clone()
    }

    /// The `claim` occurrence of this declaration of the clause node.
    pub fn claim(&self) -> &filament_exact::Origin {
        &self.claim
    }

    /// The `value`/`parameter` node of the clause's `over` parameter.
    pub fn over(&self) -> filament_exact::NodeKey {
        self.over.clone()
    }

    /// The checked Boolean condition of the `holds` atom `atom` and its
    /// evaluation slot count (FR-337). The condition reads the `over`
    /// parameter at slot 0 and nothing else of the clause. `None` for a node
    /// that is no `holds` atom of this clause.
    pub fn condition(&self, atom: FormulaNodeId) -> Option<(CheckedNode<'_>, usize)> {
        self.conditions
            .get(&atom.index())
            .map(|(body, slots)| (body.root(), *slots))
    }

    /// Whether the `holds` or aggregate atom `atom` reads one of the clause's
    /// captures (FR-337 "Captures at S3": the captures take the slots after
    /// `over` and the trigger binder), so that its value depends on the
    /// activation it is read for (FR-860).
    pub fn atom_reads_captures(&self, atom: FormulaNodeId) -> bool {
        let clause = self.clause();
        let first = 1 + usize::from(clause.trigger().is_some());
        let captures = first..first + clause.captures().len();
        if captures.is_empty() {
            return false;
        }
        let reads = |root: CheckedNode<'_>| {
            root.descendants()
                .into_iter()
                .any(|node| matches!(node.kind(), NodeKind::Local(slot) if captures.contains(slot)))
        };
        if let Some((condition, _)) = self.condition(atom) {
            return reads(condition);
        }
        self.aggregate_conditions(atom).is_some_and(|aggregate| {
            [aggregate.value, aggregate.filter, aggregate.predicate]
                .into_iter()
                .flatten()
                .chain([aggregate.threshold])
                .any(|(root, _)| reads(root))
        })
    }

    /// The aggregate atom's typed expressions and their evaluation slots.
    pub fn aggregate_conditions(
        &self,
        atom: FormulaNodeId,
    ) -> Option<CheckedAggregateConditionsRef<'_>> {
        let aggregate = self.aggregates.get(&atom.index())?;
        Some(CheckedAggregateConditionsRef {
            value: aggregate
                .value
                .as_ref()
                .map(|(body, slots)| (body.root(), *slots)),
            filter: aggregate
                .filter
                .as_ref()
                .map(|(body, slots)| (body.root(), *slots)),
            predicate: aggregate
                .predicate
                .as_ref()
                .map(|(body, slots)| (body.root(), *slots)),
            threshold: (aggregate.threshold.0.root(), aggregate.threshold.1),
        })
    }

    /// The checked Boolean guard of an `on each ... when (g)` activation and
    /// its evaluation slot count (FR-337). The guard reads the `over`
    /// parameter at slot 0 and the trigger binder at slot 1, each a model
    /// read of the activation position's current state. `None` when the
    /// activation is `on origin` or writes no `when`.
    pub fn guard(&self) -> Option<(CheckedNode<'_>, usize)> {
        self.guard
            .as_ref()
            .map(|(body, slots)| (body.root(), *slots))
    }

    /// The checked initializer of the clause's `index`th capture and its
    /// evaluation slot count (FR-337 "Captures at S3"): the number of
    /// binders in scope for it, `over`, the trigger binder of an `on each`
    /// activation and the earlier captures. `None` past the last capture.
    pub fn capture(&self, index: usize) -> Option<(CheckedNode<'_>, usize)> {
        self.captures
            .get(index)
            .map(|(body, slots)| (body.root(), *slots))
    }

    /// The first capture, in source order, that a `holds` condition of the
    /// clause reads (FR-337 "Capture observation"): its index among the
    /// captures. A condition binds the `over` parameter, the trigger binder
    /// of an `on each` activation and then the captures, so a read of the
    /// local at slot `first + j` is a read of capture `j`; the locals a
    /// condition binds itself follow them.
    pub fn captured_read(&self) -> Option<usize> {
        let first = 1 + usize::from(self.clause.trigger().is_some());
        let count = self.clause.captures().len();
        self.conditions
            .values()
            .flat_map(|(body, _)| body.root().descendants())
            .filter_map(|node| match node.kind() {
                NodeKind::Local(slot) => slot.checked_sub(first).filter(|capture| *capture < count),
                _ => None,
            })
            .min()
    }

    /// The declaration identities of the populations the clause's `holds`
    /// atoms, guard and captures name (FR-391), ascending and each once: each is required
    /// (FR-106 check 7) in every snapshot of the trace the clause is read
    /// over.
    pub fn named_populations(&self) -> Vec<String> {
        let mut named: Vec<String> = self
            .conditions
            .values()
            .chain(self.guard.as_ref())
            .chain(&self.captures)
            .flat_map(|(body, _)| body.root().descendants())
            .filter_map(|node| match node.kind() {
                NodeKind::NamedPopulation { population, .. } => Some(population.node.clone()),
                _ => None,
            })
            .collect();
        named.sort();
        named.dedup();
        named
    }
}

/// A checked standalone expression over named parameters. Its constructor
/// and every field are private to this module (ADR-011 §4).
#[derive(Debug)]
pub struct CheckedExpression {
    /// The exact checked graph that established this expression's typing.
    graph_identity: CheckedGraphIdentity,
    parameters: Vec<(String, ValueType)>,
    root: ir::CheckedBody,
    slots: usize,
    /// Compound units the expression's checked typing formed.
    formed_units: FormedUnits,
    /// NFR-011: the ceilings this expression was checked under.
    effective_limits: CheckingLimits,
}

impl CheckedExpression {
    /// Whether this expression was checked against `graph` itself.
    ///
    /// Package names and source references alone do not identify a checked
    /// graph instance: the same unit can be checked in distinct contexts.
    pub fn is_from_graph(&self, graph: &FslCheckedGraph) -> bool {
        self.graph_identity.matches(&graph.graph_identity)
    }

    /// The result type.
    pub fn value_type(&self) -> &ValueType {
        self.root.root().value_type()
    }

    /// Every `convert` loss in pre-order.
    pub fn losses(&self) -> Vec<CollectionLoss> {
        self.root.root().losses()
    }

    /// Every `deref(r).f` location, whose target existence is a runtime input
    /// requirement.
    pub fn dereferences(&self) -> Vec<Location> {
        self.root.root().dereferences()
    }

    /// The declared parameters, in evaluation-slot order -- the accessor
    /// `value::expression::CheckedPackageEvaluation::evaluate` reads to
    /// validate its caller's arguments (ADR-011 §4: evaluation never reads
    /// this type's fields directly).
    pub fn parameters(&self) -> &[(String, ValueType)] {
        &self.parameters
    }

    /// The checked expression tree evaluation runs.
    pub fn root(&self) -> CheckedNode<'_> {
        self.root.root()
    }

    /// The checked expression's whole node arena.
    pub fn body(&self) -> &ir::CheckedBody {
        &self.root
    }

    /// Source-free expression projection used by evaluator consumers.
    #[implements("FR-400-AC-2")]
    pub fn evaluator_view(&self) -> filament_checked::model::expression::CheckedExpression {
        filament_checked::construct::checked_expression(
            self.parameters.clone(),
            self.root.evaluator_view().clone(),
            self.slots,
        )
    }

    /// The evaluation slot count evaluation allocates.
    pub fn slots(&self) -> usize {
        self.slots
    }

    /// Compound units formed while checking this expression.
    pub fn formed_units(&self) -> &FormedUnits {
        &self.formed_units
    }

    /// NFR-011: the ceilings this expression was checked under. A
    /// standalone expression check applies the node ceiling only: it encodes no declaration preimage and charges no work, so the
    /// input-byte and work ceilings are recorded here as given but were not
    /// applied.
    pub fn effective_limits(&self) -> CheckingLimits {
        self.effective_limits
    }
}

/// One admitted function's evaluation-visible state: what `value::expression`'s
/// evaluator needs (name, parameters, checked body, slot count, formed units),
/// read through FR-068's public accessors without exposing `CheckedFunction`'s
/// private representation.
#[non_exhaustive]
pub struct FunctionState<'a> {
    /// The declared name.
    pub name: &'a str,
    /// The declared parameters, for argument admission.
    pub parameters: &'a [(String, ValueType)],
    /// The checked body.
    pub body: CheckedNode<'a>,
    /// The evaluation slot count.
    pub slots: usize,
    /// Compound units formed while checking this function's body.
    pub formed_units: &'a FormedUnits,
}

/// One callable function's evaluation-visible identity and signature --
/// what `value::expression::CheckedPackageEvaluation::call` needs to route a
/// runtime `QualifiedName` lookup through
/// `value::expression`'s `ReferenceEvaluation::evaluate` and validate its
/// caller's arguments, without a direct field read.
#[non_exhaustive]
pub struct CallableFunction<'a> {
    /// The minted identity `value::expression`'s `ReferenceEvaluation::evaluate`
    /// resolves against.
    pub identity: filament_exact::NodeKey,
    /// The declared parameters, for argument admission.
    pub parameters: &'a [(String, ValueType)],
    /// The declared result type.
    pub result: &'a ValueType,
}

impl CallableFunction<'_> {
    /// ADR-015 D-5: whether every parameter and result type is the same
    /// type in every package, so an importing package may call this function.
    pub fn is_importable(&self) -> bool {
        self.parameters
            .iter()
            .map(|(_, parameter)| parameter)
            .chain([self.result])
            .all(family::is_package_independent)
    }
}

/// A family `check`'s stage limit as a checking refusal's cause (L6): `CheckingLimitKind::try_from(Setting)` is the named reverse of
/// `CheckingLimitKind::setting`, and a setting no checking limit has is a
/// fault in the family, not in the input.
/// The unit precondition facts a clause may consume (FR-577). Context and
/// operation identity both have to match, and operations in a redefinition
/// family receive no transferred facts.
fn clause_preconditions<'a>(
    kind: filament_semantic_value::temporal::StateClauseKind,
    context: &filament_exact::EffectiveId,
    operation: Option<&filament_checked::key::DeclarationKey>,
    redefinition_family: &BTreeSet<filament_checked::key::DeclarationKey>,
    facts: &'a BTreeMap<
        (
            filament_exact::EffectiveId,
            filament_checked::key::DeclarationKey,
        ),
        Vec<facts::CheckedFacts>,
    >,
) -> &'a [facts::CheckedFacts] {
    match (kind, operation) {
        (filament_semantic_value::temporal::StateClauseKind::Postcondition, Some(key))
            if !redefinition_family.contains(key) =>
        {
            facts
                .get(&(context.clone(), key.clone()))
                .map_or(&[], Vec::as_slice)
        }
        _ => &[],
    }
}

/// Every selected operation that either redefines another operation or is
/// redefined by one, including the other end of each declared link.
fn redefinition_family_keys(
    models: &[crate::model::intake::SelectedModel],
) -> BTreeSet<filament_checked::key::DeclarationKey> {
    let mut family = BTreeSet::new();
    for model in models {
        for record in &model.view.domain_package().records {
            if let crate::model::domain_package::DomainPackageRecord::OperationMember(operation) =
                record
            {
                if let Some(redefined) = &operation.redefines {
                    family.insert(operation.key.clone());
                    family.insert(redefined.clone());
                }
            }
        }
    }
    family
}

/// Restore refusal order after state clauses are checked with preconditions
/// first. A stop preserves the source-order prefix that would have run.
fn refusals_in_source_order<T>(
    refusals: Vec<T>,
    mut clause_refusals: Vec<(usize, std::ops::Range<usize>)>,
    stopped_at: Option<usize>,
) -> Vec<T> {
    clause_refusals.sort_by_key(|(index, _)| *index);
    let mut held: Vec<Option<T>> = refusals.into_iter().map(Some).collect();
    let mut ordered = Vec::new();
    for (index, range) in clause_refusals {
        if stopped_at.is_some_and(|stopped| index > stopped) {
            continue;
        }
        ordered.extend(range.filter_map(|at| held.get_mut(at).and_then(Option::take)));
    }
    ordered
}

fn stopped_at_or(stopped: Option<usize>, index: usize) -> Option<usize> {
    Some(stopped.map_or(index, |at| at.min(index)))
}

fn limit_cause(limit: &fsl_foundation::diagnostic::LimitExceeded) -> CheckCause {
    match CheckingLimitKind::try_from(limit.setting()) {
        Ok(kind) => CheckCause::ResourceExhausted(Box::new(StageLimitCause {
            stage: CheckingStage::Typing,
            kind,
            limit: limit.configured_bound(),
            actual: limit.actual(),
            region: match limit.locus() {
                Some(Locus::Region(region)) => Some(region.clone()),
                Some(Locus::Occurrence(_) | Locus::Artifact { .. } | Locus::Input { .. })
                | None => None,
            },
        })),
        Err(setting) => CheckCause::InternalFault(Box::new(KeyFault::UncheckedLimit(setting))),
    }
}

/// The location of a function body.
fn body_location(index: usize, name: &str) -> Location {
    root(Origin::Body {
        function: name.to_owned(),
        index,
    })
}

/// The location of a state clause.
fn clause_location(index: usize, name: &str) -> Location {
    root(Origin::StateClause {
        clause: name.to_owned(),
        index,
    })
}

fn root(origin: Origin) -> Location {
    Location::root(origin)
}

/// The first directed prerequisite cycle in source order. A verification
/// plan is a sidecar, so its graph is checked before clause checking begins
/// (FR-753, FSpec FR-192).
fn verification_plan_cycle(
    plan: &fsl_forms::VerificationPlanForm,
) -> Option<Vec<(String, String)>> {
    let steps = &plan.steps;
    let indices: BTreeMap<&str, usize> = steps
        .iter()
        .enumerate()
        .map(|(index, step)| (step.name.name.as_str(), index))
        .collect();
    let mut state = vec![0_u8; steps.len()];
    let mut next_dependency = vec![0_usize; steps.len()];
    for start in 0..steps.len() {
        if state[start] != 0 {
            continue;
        }
        let mut active = vec![start];
        state[start] = 1;
        while let Some(&node) = active.last() {
            let dependencies = &steps[node].depends;
            if next_dependency[node] == dependencies.len() {
                state[node] = 2;
                active.pop();
                continue;
            }
            let dependency_index = next_dependency[node];
            next_dependency[node] += 1;
            let dependency = dependencies.get(dependency_index)?;
            let Some(&target) = indices.get(dependency.name.as_str()) else {
                continue;
            };
            match state[target] {
                0 => {
                    state[target] = 1;
                    active.push(target);
                }
                1 => {
                    let cycle_start = active.iter().position(|&member| member == target)?;
                    let members = active.get(cycle_start..)?;
                    let mut edges: Vec<(String, String)> = members
                        .windows(2)
                        .filter_map(|edge| {
                            Some((
                                steps.get(*edge.first()?)?.name.name.clone(),
                                steps.get(*edge.last()?)?.name.name.clone(),
                            ))
                        })
                        .collect();
                    edges.push((
                        steps.get(node)?.name.name.clone(),
                        steps.get(target)?.name.name.clone(),
                    ));
                    return Some(edges);
                }
                _ => {}
            }
        }
    }
    None
}

/// The first S3 refusal in one plan's source order. These checks resolve
/// references that do not require the completed clause graph; the graph
/// itself is checked separately before clause assembly (FR-753/FSpec FR-192).
#[implements("FSpec-FR-192-AC-13", "FSpec-FR-192-AC-14")]
fn verification_plan_claim_exists(
    package: &PackageDeclarations,
    step: &fsl_forms::VerificationStepForm,
) -> bool {
    let name = step.claim.name.as_str();
    let local = package
        .state_clauses
        .iter()
        .any(|clause| clause.name.as_str() == name)
        || package
            .temporal_clauses
            .iter()
            .any(|clause| clause.form.name.name.as_str() == name)
        || package
            .state_graph_claims
            .iter()
            .any(|claim| claim.form.name.name.as_str() == name)
        || package
            .hybrid_claims
            .iter()
            .any(|claim| claim.form.name.name.as_str() == name)
        || package
            .hyper_clauses
            .iter()
            .any(|claim| claim.name() == name)
        || package
            .refinements
            .iter()
            .any(|claim| claim.form.name.name.as_str() == name)
        || package
            .probabilistic
            .iter()
            .any(|declaration| match declaration {
                ProbabilisticDeclaration::Claim(claim) => claim.name.name.as_str() == name,
                ProbabilisticDeclaration::Random(_)
                | ProbabilisticDeclaration::Reward(_)
                | ProbabilisticDeclaration::Delay(_)
                | ProbabilisticDeclaration::Workload(_) => false,
            })
        || package
            .functions
            .iter()
            .any(|function| function.name == name);
    if local {
        return true;
    }
    match &step.claim.segments[..] {
        [qualifier, imported_name] => package.imports.get(qualifier).is_some_and(|import| {
            import.graph.state_clause(imported_name).is_some()
                || import.graph.callable(imported_name).is_some()
        }),
        [model_alias, object_name, operation_name] if step.method.name == "model_based_test" => {
            let object = fsl_forms::NameForm::new(object_name.clone(), step.claim.span);
            package.models.iter().any(|model| {
                model.alias() == Some(model_alias.as_str())
                    && model.object_type_named(&object).is_some_and(|object| {
                        model.operation_effect_inputs().any(|(_, operation)| {
                            model.effective_id(&operation.owner).as_ref() == Some(&object)
                                && crate::model::intake::member_identity_name(
                                    &operation.owner.node,
                                    &operation.key.node,
                                ) == Some(operation_name.as_str())
                        })
                    })
            })
        }
        _ => false,
    }
}

#[ix_trace_rs::string_edge]
fn verification_plan_refusal(
    package: &PackageDeclarations,
    plan: &fsl_forms::VerificationPlanForm,
) -> Option<CheckCause> {
    let mut names = BTreeMap::new();
    for step in &plan.steps {
        if let Some(first) = names.insert(step.name.name.as_str(), step.name.span) {
            return Some(CheckCause::DuplicateVerificationStep {
                name: step.name.name.clone(),
                first,
                second: step.name.span,
            });
        }
    }
    for step in &plan.steps {
        if !verification_plan_claim_exists(package, step) {
            return Some(CheckCause::MissingQualifiedName(step.claim.clone()));
        }
        if !matches!(
            step.method.name.as_str(),
            "model_check"
                | "contract_check"
                | "value_check"
                | "probabilistic_exact"
                | "probabilistic_statistical"
                | "hybrid_solver"
                | "schedulability"
                | "model_based_test"
                | "simulate"
                | "replay"
        ) {
            return Some(CheckCause::MissingQualifiedName(step.method.clone()));
        }
        if step.method.name == "schedulability"
            && package
                .temporal_clauses
                .iter()
                .any(|clause| clause.form.name.name == step.claim.name)
        {
            return Some(CheckCause::VerificationPlanInapplicableMethod {
                method: step.method.name.clone(),
                span: step.method.span,
            });
        }
        if !package.declared_type_spans.contains_key(&step.domain.name)
            && !package
                .unit_alias_names
                .iter()
                .any(|name| name == &step.domain.name)
            && !package
                .models
                .iter()
                .any(|model| model.object_type_named(&step.domain).is_some())
        {
            return Some(CheckCause::MissingQualifiedName(step.domain.clone()));
        }
        if step.bound.as_deref() == Some("0") {
            return Some(CheckCause::VerificationPlanBoundZero {
                span: step.bound_span.unwrap_or(step.span),
            });
        }
        for dependency in &step.depends {
            if !names.contains_key(dependency.name.as_str()) {
                return Some(CheckCause::MissingQualifiedName(fsl_forms::NameForm {
                    name: dependency.name.clone(),
                    segments: vec![dependency.name.clone()].into(),
                    span: dependency.span,
                }));
            }
        }
    }
    None
}

/// Internal declared-span key for a timed source. Timed declarations have a
/// source span but no distinct `Origin` variant; the spaced name cannot
/// collide with an FSL declaration name.
fn time_source_origin(index: usize) -> String {
    format!("time source {index}")
}

/// Internal declared-span key for a refinement declaration: the region of the
/// nodes its class catalog mints (FR-375). Spaced, so it names no declared
/// type.
fn refinement_origin(name: &str) -> String {
    format!("refinement {name}")
}

/// Internal declared-span key for a timed source's qualified operation name.
fn time_operation_origin(index: usize) -> String {
    format!("time source {index} operation")
}

/// FR-115: one [`CheckedOperationFrame`] per distinct (declaring type,
/// operation name) in `named`, in first-named order. Every clause and
/// attempt naming one operation is bound to the same anchor and frame node
/// and the same frame occurrence (FR-105, FR-104-AC-5), so the first
/// occurrence stands for all of them.
fn operation_frames<'a>(
    named: impl Iterator<Item = (&'a ClauseOperation, &'a lowering::OperationBinding)>,
) -> Vec<CheckedOperationFrame> {
    let mut frames: Vec<CheckedOperationFrame> = Vec::new();
    for (operation, binding) in named {
        let seen = frames.iter().any(|known| {
            known.operation.declaring == operation.declaring
                && known.operation.declaration.name() == operation.declaration.name()
        });
        if !seen {
            frames.push(CheckedOperationFrame {
                operation: operation.clone(),
                anchor: binding.anchor.clone(),
                frame: binding.frame.clone(),
                frame_origin: binding.frame_origin.clone(),
            });
        }
    }
    frames
}

fn invalid_dispatch(
    location: Location,
    detail: InvalidDispatchDeclaration,
) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location,
        cause: Box::new(CheckCause::InvalidDispatchDeclaration(Box::new(detail))),
    }
}

/// One dispatch-table function index against the dispatch operation it must
/// conform to: `expected_arity` is the receiver plus every declared
/// argument, `result` is `Boolean` for a precondition (clause or combinator)
/// and the operation's own declared result for a body -- validates every
/// dispatch table/candidate index and signature arity/type upfront, rather
/// than trusting a caller-supplied table at evaluation time. A function that
/// exists (valid `index`) is located at its own real
/// [`Origin::Body`]; an out-of-range `index` names no real declaration to
/// point at, so it is located at [`Origin::Expression`] instead.
/// `signatures` are the functions' resolved signatures, index-aligned with
/// `functions`, so a candidate's parameter and result types compare
/// directly with `operation.parameters`/`.result`.
fn validate_dispatch_function(
    signatures: &[Signature],
    index: usize,
    call_parameters: &[ValueType],
    result: &ValueType,
    role: DispatchFunctionRole,
) -> Result<(), SemanticCheckRefusal> {
    let Some(signature) = signatures.get(index) else {
        return Err(invalid_dispatch(
            root(Origin::Expression),
            InvalidDispatchDeclaration::FunctionOutOfRange { role, index },
        ));
    };
    let location = root(Origin::Body {
        function: signature.name.clone(),
        index,
    });
    let expected_arity = call_parameters.len() + 1;
    if signature.parameters.len() != expected_arity {
        return Err(invalid_dispatch(
            location,
            InvalidDispatchDeclaration::Arity {
                role,
                index,
                declared: signature.parameters.len(),
                expected: expected_arity,
            },
        ));
    }
    let mismatched = signature
        .parameters
        .iter()
        .skip(1)
        .map(|(_, value_type)| value_type)
        .zip(call_parameters)
        .any(|(declared, expected)| declared != expected);
    if mismatched {
        return Err(invalid_dispatch(
            location,
            InvalidDispatchDeclaration::ParameterType { role, index },
        ));
    }
    if &signature.result != result {
        return Err(invalid_dispatch(
            location,
            InvalidDispatchDeclaration::ResultType { role, index },
        ));
    }
    Ok(())
}

/// Resolve one declared function's own `TypeForm` parameters and
/// result to the kernel `ValueType` (E3, `check::type_form::
/// resolve_type_form`), collecting every refusal across the whole signature
/// rather than stopping at the first, matching this module's own
/// ambiguous-name and dispatch-validation loops' all-refusals-before-any-
/// charge style.
fn resolve_signature(
    scope: &Scope,
    function: &FunctionDeclaration,
    location: &Location,
) -> Result<check::ResolvedSignature, Vec<SemanticCheckRefusal>> {
    let mut refusals = Vec::new();
    let mut parameters = Vec::with_capacity(function.parameters.len());
    let types = scope.for_declaration(&function.name);
    for (name, type_form) in &function.parameters {
        match type_form::resolve_type_form(&types, type_form, location) {
            Ok(value_type) => parameters.push((name.clone(), value_type)),
            Err(refusal) => refusals.push(refusal),
        }
    }
    match type_form::resolve_type_form(&types, &function.result, location) {
        Ok(result) if refusals.is_empty() => Ok((parameters, result)),
        Ok(_) => Err(refusals),
        Err(refusal) => {
            refusals.push(refusal);
            Err(refusals)
        }
    }
}

/// A refused or exhausted type admission as the check refusal that reports it.
fn type_admission(failure: filament_semantic_value::declaration::EnvironmentFailure) -> CheckCause {
    let cause = assemble::environment_cause(failure);
    let limit = if let AssemblyCause::TypeLimit(limit) = &cause {
        Some(Box::new(limit.clone()))
    } else {
        None
    };
    CheckCause::TypeAdmission {
        code: cause.code(),
        cause: cause.catalog_code().cause(),
        limit,
    }
}

/// A refused staged-admission read as a refusal: a ceiling or storage failure
/// keeps its type-admission cause, anything else is a broken invariant.
fn pending_refusal(
    failure: filament_semantic_value::declaration::PendingFieldFailure,
) -> CheckCause {
    use filament_semantic_value::declaration::PendingFieldFailure;
    match failure {
        PendingFieldFailure::Limit(limit) => {
            type_admission(filament_semantic_value::declaration::EnvironmentFailure::Limit(limit))
        }
        PendingFieldFailure::Storage(storage) => type_admission(storage),
        other => CheckCause::InternalFault(Box::new(KeyFault::PendingField(format!("{other:?}")))),
    }
}

/// The temporal clause index a `temporal <index> ...` type-declaration origin
/// names, `None` for any other origin name.
#[ix_trace_rs::string_edge]
fn temporal_declaration_index(origin: &str) -> Option<usize> {
    origin
        .strip_prefix("temporal ")?
        .split_whitespace()
        .next()?
        .parse::<usize>()
        .ok()
}

/// The package-wide `s3.nodes` running total the declarations start from: the
/// units the synthesis claim bodies already used (NFR-011: the bound is per
/// checked package).
#[implements("FR-255-AC-54")]
const fn seed_nodes_used(synthesis_nodes: u64) -> u64 {
    synthesis_nodes
}

impl PackageDeclarations {
    #[ix_trace_rs::string_edge]
    fn synthesis_domain_type(&self, name: &str) -> Option<ValueType> {
        self.aliases
            .iter()
            .find_map(|(alias, value_type)| (alias == name).then(|| value_type.clone()))
            .or_else(|| {
                self.enums
                    .iter()
                    .find(|enumeration| enumeration.name == name)
                    .map(|enumeration| ValueType::Enum(enumeration.shape()))
            })
            .or_else(|| {
                self.types
                    .composites()
                    .find(|composite| composite.name() == name)
                    .map(|composite| ValueType::Composite(composite.key()))
            })
            // The mathematical `Integer` is a builtin no declaration names;
            // it is the one builtin whose value set has no finite bound.
            .or_else(|| (name == "Integer").then_some(ValueType::Integer))
    }

    /// Check every function: duplicate names, declared types, typing, static
    /// definedness and termination, in that order. Every refusal is made
    /// before any charge; a reached checking limit is `stage_limit_exceeded`
    /// and yields no admission verdict.
    ///
    /// `mode` is `CheckMode::Linked` (every definedness obligation proved at
    /// check) or `CheckMode::Kernel` (FR-495: a function body records no
    /// range, nonzero, presence, rational-range or nonempty-reduction
    /// obligation; the evaluator meets each at run time). A termination
    /// measure is checked as under `Linked` in both modes.
    pub fn check(
        self,
        mode: CheckMode,
        limits: CheckingLimits,
        reward_evaluator: &dyn RewardEvaluator,
    ) -> Result<FslCheckedGraph, Vec<SemanticCheckRefusal>> {
        self.check_with_cancel(mode, limits, reward_evaluator, &Cancel::new())
    }

    /// Check the unit while preserving refusals that belong to individual
    /// protocol declarations in the returned graph (FR-383 per-protocol
    /// results). Unit-level refusals still prevent a graph from being
    /// returned.
    pub fn check_with_protocol_results(
        self,
        mode: CheckMode,
        limits: CheckingLimits,
        reward_evaluator: &dyn RewardEvaluator,
    ) -> Result<FslCheckedGraph, Vec<SemanticCheckRefusal>> {
        self.check_with_protocol_results_and_cancel(mode, limits, reward_evaluator, &Cancel::new())
    }

    /// [`Self::check`] under a caller-owned [`Cancel`] handle (FR-276): the
    /// contract meter, the measure pass and the typer's node charge poll it
    /// at every charge, so a cancelled handle stops the check at its next
    /// charge, inside a declaration as well as between them. The stop is a
    /// refusal list like a reached work budget; a caller that holds the
    /// handle reads [`Cancel::tripped`] to tell the two apart.
    #[implements("FR-276-AC-2")]
    pub fn check_with_cancel(
        self,
        mode: CheckMode,
        limits: CheckingLimits,
        reward_evaluator: &dyn RewardEvaluator,
        cancel: &Cancel,
    ) -> Result<FslCheckedGraph, Vec<SemanticCheckRefusal>> {
        let mut protocol_refusals = Vec::new();
        let outcome = self.check_retaining_protocols(
            mode,
            limits,
            cancel,
            reward_evaluator,
            false,
            false,
            &mut protocol_refusals,
        );
        let flatten = |results: &[ProtocolCheckRefusal]| -> Vec<SemanticCheckRefusal> {
            results
                .iter()
                .flat_map(|result| result.refusals.iter().cloned())
                .collect()
        };
        match outcome {
            Ok(graph) if graph.protocol_refusals.is_empty() => Ok(graph),
            Ok(graph) => Err(flatten(&graph.protocol_refusals)),
            // The check stopped after the refinements, so the protocol
            // refusals lead the list, in the order they were found. A
            // cancelled check already carries them in its list.
            Err(refusals) if cancel.tripped().is_some() => Err(refusals),
            Err(refusals) => {
                let mut all = flatten(&protocol_refusals);
                all.extend(refusals);
                Err(all)
            }
        }
    }

    /// [`Self::check_with_protocol_results`] under a caller-owned
    /// [`Cancel`] handle.
    #[implements("FR-503-AC-5")]
    #[implements("FR-503-AC-6")]
    #[implements("FR-276-AC-2")]
    pub fn check_with_protocol_results_and_cancel(
        self,
        mode: CheckMode,
        limits: CheckingLimits,
        reward_evaluator: &dyn RewardEvaluator,
        cancel: &Cancel,
    ) -> Result<FslCheckedGraph, Vec<SemanticCheckRefusal>> {
        self.check_retaining_protocols(
            mode,
            limits,
            cancel,
            reward_evaluator,
            true,
            false,
            &mut Vec::new(),
        )
    }

    /// Continue through a unit-level state-clause refusal so independent
    /// protocol declarations can still be checked and reported by the
    /// compiler. Public strict and protocol-results entry points keep their
    /// established stop behavior.
    pub fn check_with_protocol_continuation_and_cancel(
        self,
        mode: CheckMode,
        limits: CheckingLimits,
        reward_evaluator: &dyn RewardEvaluator,
        cancel: &Cancel,
    ) -> Result<FslCheckedGraph, Vec<SemanticCheckRefusal>> {
        self.check_retaining_protocols(
            mode,
            limits,
            cancel,
            reward_evaluator,
            true,
            true,
            &mut Vec::new(),
        )
    }

    /// The check proper. `protocol_check_refusals` receives every refusal a
    /// protocol declaration's own checks produced, including when a later
    /// unit-level refusal prevents a graph from being returned.
    /// `independent_protocols` lets the stages after the refinements run past
    /// a refused protocol so the other protocols keep their results (FR-383);
    /// without it the check ends there and reports the refusals found so far,
    /// since the later stages would only add consequences of the refusal (an
    /// unkeyed reference to the protocol, a work budget it already spent).
    #[allow(
        clippy::too_many_arguments,
        reason = "one internal pipeline entry whose callers pass the stage flags; a parameter struct is a separate refactor"
    )]
    #[implements(
        "FR-503-AC-5",
        "FR-503-AC-6",
        "FR-531-AC-65",
        "FR-1048-AC-1",
        "FR-1048-AC-8",
        "FR-096-AC-1",
        "FR-136-AC-11"
    )]
    #[implements("FSpec-FR-322-AC-267")]
    #[implements("FR-397-AC-10")]
    #[implements("FR-212-AC-3")]
    fn check_retaining_protocols(
        mut self,
        mode: CheckMode,
        limits: CheckingLimits,
        cancel: &Cancel,
        reward_evaluator: &dyn RewardEvaluator,
        independent_protocols: bool,
        continue_state_clause_refusals: bool,
        protocol_check_refusals: &mut Vec<ProtocolCheckRefusal>,
    ) -> Result<FslCheckedGraph, Vec<SemanticCheckRefusal>> {
        for plan in &self.verification_plans {
            if let Some(cause) = verification_plan_refusal(&self, plan) {
                return Err(vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(cause),
                }]);
            }
            if let Some(edges) = verification_plan_cycle(plan) {
                return Err(vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::DefinitionCycle { edges }),
                }]);
            }
        }
        for synthesis in &self.synthesis_forms {
            let Some(domain_type) = self.synthesis_domain_type(&synthesis.domain.name) else {
                continue;
            };
            if let Some(component) = synthesis::first_unbounded_component(&self.types, &domain_type)
            {
                return Err(vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::SynthesisUnboundedDomain {
                        component,
                        span: synthesis.domain.span,
                    }),
                }]);
            }
        }
        // FR-230: S2 retains every timed declaration independent of header
        // selection. S3 owns the facet gate and keeps incomplete timed
        // constructs from silently entering the checked package.
        if !self.timed_forms.is_empty() {
            let required = crate::value::layer::HeaderLayer::TemporalComplete;
            let selected = self.header_layers.clone();
            let admitted = crate::value::layer::HeaderLayer::closure(&selected).contains(&required);
            let units = time_units::TimeUnits::new(
                &self.units,
                &self.nominal_spans,
                &self.models,
                &self.dimension_equivalences,
                &self.source,
                &self.package_name,
            )
            .owned_by(&self.source_owners, &self.package_name);
            // The model a `time invariant` or `urgent` declaration belongs
            // to (FR-230 "Timed facet gate"): the one model the unit's
            // `time` members name, else the unit's one selected model.
            let timed_model: Option<&str> = {
                let named: std::collections::BTreeSet<&str> = self
                    .timed_forms
                    .iter()
                    .filter_map(|form| match form {
                        TimedDeclaration::TimeSource { form, .. } => Some(form.model.name.as_str()),
                        TimedDeclaration::TimeInvariant(_)
                        | TimedDeclaration::Urgent(_)
                        | TimedDeclaration::ClockType(_) => None,
                    })
                    .collect();
                match (named.len(), self.models.as_slice()) {
                    (1, _) => named.into_iter().next(),
                    (0, [model]) => model.alias(),
                    _ => None,
                }
            };
            let mut seen_time_sources = BTreeMap::new();
            let refusals = self
                .timed_forms
                .iter()
                .filter_map(|form| {
                    if admitted {
                        if let TimedDeclaration::TimeSource {
                            form: source,
                            owner,
                        } = form
                        {
                            // FR-480 "Selections and imports": the model the
                            // time source's own unit binds its alias to.
                            let alias = source.model.name.as_str();
                            let timed = self
                                .model_spellings
                                .model(&self.models, self.source_owners.get(owner), alias)
                                .or_else(|| {
                                    self.models.iter().find(|model| {
                                        model.visible_in(self.source_owners.get(owner))
                                            && model.source_object_time_node(alias).is_some()
                                    })
                                });
                            // FR-230: at most one `time` member per state model, so
                            // two aliases of one package are one key; an alias
                            // that did not resolve keys by its spelling.
                            let identity = timed.map(|model| &model.selection().identity);
                            let key = (identity, if identity.is_some() { "" } else { alias });
                            if let Some(&first) = seen_time_sources.get(&key) {
                                return Some(SemanticCheckRefusal {
                                    location: root(Origin::Expression),
                                    cause: Box::new(CheckCause::Temporal(Edge::new(
                                        TemporalCause::DuplicateTimeSource {
                                            model: source.model.name.clone(),
                                            first,
                                            span: source.span,
                                        },
                                    ))),
                                });
                            }
                            seen_time_sources.insert(key, source.span);
                            if let Some(model) = timed {
                                let model_nodes = model.source_object_time_node(alias).map_or_else(
                                    || model.object_type_model_node_keys(),
                                    |node| vec![node],
                                );
                                let [model_node] = model_nodes.as_slice() else {
                                    let cause = if model_nodes.is_empty() {
                                        TemporalCause::MissingTimedModel {
                                            name: source.model.name.clone(),
                                            span: source.model.span,
                                        }
                                    } else {
                                        TemporalCause::AmbiguousTimedModel {
                                            name: source.model.name.clone(),
                                            span: source.model.span,
                                        }
                                    };
                                    return Some(SemanticCheckRefusal {
                                        location: root(Origin::Expression),
                                        cause: Box::new(CheckCause::Temporal(Edge::new(cause))),
                                    });
                                };
                                let target = match units.target(&source.unit.name) {
                                    Ok(Some(target)) => target,
                                    Ok(None) => {
                                        return Some(SemanticCheckRefusal {
                                            location: root(Origin::Expression),
                                            cause: Box::new(CheckCause::Temporal(Edge::new(
                                                TemporalCause::MalformedTimeUnit {
                                                    name: source.unit.name.clone(),
                                                    span: source.unit.span,
                                                },
                                            ))),
                                        });
                                    }
                                    Err(cause) => {
                                        return Some(SemanticCheckRefusal {
                                            location: root(Origin::Expression),
                                            cause: Box::new(CheckCause::Temporal(Edge::new(
                                                TemporalCause::TimeQuantity {
                                                    cause: Box::new(cause),
                                                    span: source.unit.span,
                                                },
                                            ))),
                                        });
                                    }
                                };
                                let mut tick_operation_key = None;
                                let mut tick_operation_span = None;
                                let source_kind = match &source.source {
                                    fsl_forms::TimeSourceSyntax::Dense => TimeSourceKind::Dense,
                                    fsl_forms::TimeSourceSyntax::Tick { operation, period } => {
                                        let operations = model.tick_operation_keys(operation);
                                        let [resolved] = operations.as_slice() else {
                                            let cause = if operations.is_empty() {
                                                TemporalCause::MissingTickOperation {
                                                    name: operation.name.clone(),
                                                    span: operation.span,
                                                }
                                            } else {
                                                TemporalCause::AmbiguousTickOperation {
                                                    name: operation.name.clone(),
                                                    span: operation.span,
                                                }
                                            };
                                            return Some(SemanticCheckRefusal {
                                                location: root(Origin::Expression),
                                                cause: Box::new(CheckCause::Temporal(Edge::new(
                                                    cause,
                                                ))),
                                            });
                                        };
                                        tick_operation_key = Some((*resolved).clone());
                                        tick_operation_span = Some(operation.span);
                                        let magnitude = match probabilistic::exact_value(
                                            &period.magnitude,
                                            limits.rational_bits(),
                                        ) {
                                            Ok(value) => value,
                                            Err(probabilistic::ExactFault::ZeroDenominator) => {
                                                return Some(SemanticCheckRefusal {
                                                    location: root(Origin::Expression),
                                                    cause: Box::new(CheckCause::Temporal(
                                                        Edge::new(TemporalCause::ZeroDenominator {
                                                            span: period.magnitude.span,
                                                        }),
                                                    )),
                                                });
                                            }
                                            Err(probabilistic::ExactFault::AboveCeiling {
                                                bits,
                                            }) => {
                                                return Some(SemanticCheckRefusal {
                                                    location: root(Origin::Expression),
                                                    cause: Box::new(CheckCause::ResourceExhausted(
                                                        Box::new(StageLimitCause {
                                                            stage: CheckingStage::Typing,
                                                            kind: CheckingLimitKind::RationalBits,
                                                            limit: limits.rational_bits(),
                                                            actual: u128::from(bits),
                                                            region: region::region(
                                                                &self.source,
                                                                self.embedding.as_deref(),
                                                                period.magnitude.span,
                                                            ),
                                                        }),
                                                    )),
                                                });
                                            }
                                        };
                                        let converted = match units.convert(
                                            &magnitude,
                                            &period.unit.name,
                                            &target,
                                        ) {
                                            Ok(value) => value,
                                            Err(cause) => {
                                                // A period of another time
                                                // dimension refuses at the
                                                // period; one that is no time
                                                // unit, at the unit.
                                                let span = if matches!(
                                                    cause,
                                                    TimeUnitCause::OtherTimeDimension { .. }
                                                ) {
                                                    period.span
                                                } else {
                                                    period.unit.span
                                                };
                                                return Some(SemanticCheckRefusal {
                                                    location: root(Origin::Expression),
                                                    cause: Box::new(CheckCause::Temporal(
                                                        Edge::new(TemporalCause::TimeQuantity {
                                                            cause: Box::new(cause),
                                                            span,
                                                        }),
                                                    )),
                                                });
                                            }
                                        };
                                        if converted.is_zero()
                                            || converted.numerator().is_negative()
                                        {
                                            return Some(SemanticCheckRefusal {
                                                location: root(Origin::Expression),
                                                cause: Box::new(CheckCause::Temporal(Edge::new(
                                                    TemporalCause::InvalidTickPeriod {
                                                        span: period.span,
                                                    },
                                                ))),
                                            });
                                        }
                                        TimeSourceKind::Tick {
                                            operation: resolved.node.clone(),
                                            period: converted,
                                        }
                                    }
                                };
                                self.time_sources.push(ModelTimeSource {
                                    model: source.model.name.clone(),
                                    span: source.span,
                                    declared_in: self.source_owners.get(owner).cloned(),
                                    model_node: model_node.clone(),
                                    tick_operation_key,
                                    tick_operation_span,
                                    tick_operation_anchor: None,
                                    source: source_kind,
                                    unit: source.unit.name.clone(),
                                    unit_node: target.unit(),
                                    time_dimension: target.dimension(),
                                    nominal_nodes: target.nominal_nodes().to_vec(),
                                });
                                return None;
                            }
                            return Some(SemanticCheckRefusal {
                                location: root(Origin::Expression),
                                cause: Box::new(CheckCause::Temporal(Edge::new(
                                    TemporalCause::MissingTimedModel {
                                        name: source.model.name.clone(),
                                        span: source.model.span,
                                    },
                                ))),
                            });
                        }
                        // FR-230 "Clock-typed positions": a `Clock` in a
                        // declared type position is admitted (the assembler
                        // kept its declaration out of the value world); one
                        // inside an expression has no checked form.
                        if let TimedDeclaration::ClockType(position) = form {
                            return match position.site {
                                ClockSite::Declaration => None,
                                // FR-230 "Records, tuples and unions": a
                                // clock-bearing value read whole, or a
                                // literal with a clock component outside a
                                // reset.
                                ClockSite::Expression(used) => Some(SemanticCheckRefusal {
                                    location: root(Origin::Expression),
                                    cause: Box::new(CheckCause::Temporal(Edge::new(match used {
                                        ClockUse::Literal => TemporalCause::ClockWrite {
                                            span: position.span,
                                        },
                                        ClockUse::Conversion
                                        | ClockUse::Instances
                                        | ClockUse::Accumulation => {
                                            TemporalCause::ClockReadOutsideConstraint {
                                                span: position.span,
                                            }
                                        }
                                    }))),
                                }),
                            };
                        }
                        // A time invariant and an `urgent` declaration are
                        // checked with the clauses they read (`timed_model`).
                        return None;
                    }
                    let cause =
                        CheckCause::Temporal(Edge::new(TemporalCause::TimedFacetRequired {
                            construct: form.construct(),
                            owner: form.owner(timed_model).to_owned(),
                            selected: selected.clone(),
                            required,
                            span: form.span(),
                        }));
                    Some(SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(cause),
                    })
                })
                .collect::<Vec<_>>();
            if !refusals.is_empty() {
                return Err(refusals);
            }
        }
        // The checking stage's work meter, created before the timed reader so
        // its unfoldings and every later charge draw on the one budget.
        let contract_meter_limits = filament_exact::ScalarLimits {
            work_units: limits.work_budget(),
            integer_bits: limits.rational_bits(),
            ..family::SCALAR_LIMITS_UNLIMITED
        };
        let mut contract_meter =
            filament_exact::Meter::new(contract_meter_limits).with_cancel(cancel.clone());
        // FR-230: the clocks of each timed model, read out of the state
        // clauses before they are typed.
        let timed_drafts = {
            let units = time_units::TimeUnits::new(
                &self.units,
                &self.nominal_spans,
                &self.models,
                &self.dimension_equivalences,
                &self.source,
                &self.package_name,
            )
            .owned_by(&self.source_owners, &self.package_name);
            timed_model::prepare(
                &timed_model::Inputs {
                    models: &self.models,
                    types: &self.types,
                    time_sources: &self.time_sources,
                    timed_forms: &self.timed_forms,
                    source_owners: &self.source_owners,
                    spellings: &self.model_spellings,
                    clock_reading: &self.clock_reading,
                    operation_bodies: &self.operation_bodies,
                    units: &units,
                    rational_bits: limits.rational_bits(),
                    nodes: limits.nodes(),
                    model_spans: &self.declared_type_spans,
                    locate: &|span| region::region(&self.source, self.embedding.as_deref(), span),
                },
                &mut self.state_clauses,
                &mut contract_meter,
            )
            .map_err(|refusal| vec![refusal])?
        };
        // FR-096: a family limit's locus resolves through the unit's spans.
        let regions = self.regions();
        let Self {
            abstractions: self_abstractions,
            alias_names: self_alias_names,
            aliases: self_aliases,
            clause_declaration_spans: self_clause_declaration_spans,
            clock_reading: self_clock_reading,
            clock_units: self_clock_units,
            compositions: self_compositions,
            decimal_literal_limits: self_decimal_literal_limits,
            declared_site_spans: self_declared_site_spans,
            declared_type_spans: self_declared_type_spans,
            dimension_equivalences: self_dimension_equivalences,
            dispatch_operations: self_dispatch_operations,
            dispatch_tables: self_dispatch_tables,
            embedding: self_embedding,
            emit_unwritten_protocols: self_emit_unwritten_protocols,
            emit_unwritten_refinements: self_emit_unwritten_refinements,
            emit_unwritten_timed_members: self_emit_unwritten_timed_members,
            enums: self_enums,
            execution_point_keys: self_execution_point_keys,
            extension_forms: self_extension_forms,
            function_modes: self_function_modes,
            function_selections: self_function_selections,
            function_sources: self_function_sources,
            functions: self_functions,
            guarantees: self_guarantees,
            header_layers: self_header_layers,
            held_extensions: self_held_extensions,
            hybrid_claims: self_hybrid_claims,
            hybrids: self_hybrids,
            hyper_clauses: self_hyper_clauses,
            ieee_profile: self_ieee_profile,
            imports: self_imports,
            integer_division: self_integer_division,
            model_clauses: self_model_clauses,
            model_inputs: self_model_inputs,
            model_operations: self_model_operations,
            model_records: self_model_records,
            model_spellings: self_model_spellings,
            model_type_aliases: self_model_type_aliases,
            models: self_models,
            native_names: self_native_names,
            nominal_spans: self_nominal_spans,
            operation_clauses: self_operation_clauses,
            operations: self_operations,
            package_name: self_package_name,
            pending_types: self_pending_types,
            probabilistic: self_probabilistic,
            profile_selections: self_profile_selections,
            protocol_attempts: self_protocol_attempts,
            protocol_profile: self_protocol_profile,
            protocols: self_protocols,
            refinement_internals: self_refinement_internals,
            refinement_support: self_refinement_support,
            refinements: self_refinements,
            relationships: self_relationships,
            resolved_signatures: self_resolved_signatures,
            selected_exact_identity_rows: self_selected_exact_identity_rows,
            selected_tuple_declaration_rows: self_selected_tuple_declaration_rows,
            selected_views: self_selected_views,
            source: self_source,
            source_object_identity_fields: self_source_object_identity_fields,
            source_owners: self_source_owners,
            sources: self_sources,
            state_clauses: self_state_clauses,
            state_graph_claims: self_state_graph_claims,
            synthesis_forms: self_synthesis_forms,
            synthesized_spans: self_synthesized_spans,
            task_set_forms: self_task_set_forms,
            temporal_clauses: self_temporal_clauses,
            temporal_selections: self_temporal_selections,
            terminals: self_terminals,
            time_sources: mut self_time_sources,
            type_invariants: self_type_invariants,
            types: self_types,
            unit_alias_names: self_unit_alias_names,
            units: self_units,
            untyped_members: self_untyped_members,
            variant_types: self_variant_types,
            verification_plans: self_verification_plans,
            ..
        } = self;
        let mut refusals = Vec::new();
        let mut unit_refusals = Vec::new();
        // FSL FR-246: the task sets and the claims over them. They are timed
        // forms, so FR-230's facet gate admits them; every defect is reported.
        let mut checked_task_sets = CheckedTaskSets::default();
        let mut task_sets_admitted = false;
        if !self_task_set_forms.is_empty() {
            let required = crate::value::layer::HeaderLayer::TemporalComplete;
            let selected = self_header_layers.clone();
            let admitted = crate::value::layer::HeaderLayer::closure(&selected).contains(&required);
            task_sets_admitted = admitted;
            if admitted {
                let units = time_units::TimeUnits::new(
                    &self_units,
                    &self_nominal_spans,
                    &self_models,
                    &self_dimension_equivalences,
                    &self_source,
                    &self_package_name,
                );
                let checked = task_set::check(
                    &self_task_set_forms,
                    &units,
                    limits.rational_bits(),
                    &self_package_name,
                );
                for finding in checked.findings {
                    refusals.push(SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(match finding {
                            task_set::Finding::Cause(cause) => {
                                CheckCause::Temporal(Edge::new(cause))
                            }
                            task_set::Finding::RationalBits { span, bits } => {
                                CheckCause::ResourceExhausted(Box::new(StageLimitCause {
                                    stage: CheckingStage::Typing,
                                    kind: CheckingLimitKind::RationalBits,
                                    limit: limits.rational_bits(),
                                    actual: u128::from(bits),
                                    region: region::region(
                                        &self_source,
                                        self_embedding.as_deref(),
                                        span,
                                    ),
                                }))
                            }
                        }),
                    });
                }
                checked_task_sets = checked.model;
            } else {
                refusals.extend(self_task_set_forms.iter().map(|form| SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::Temporal(Edge::new(
                        TemporalCause::TimedFacetRequired {
                            construct: form.construct(),
                            owner: form.owner(),
                            selected: selected.clone(),
                            required,
                            span: form.span(),
                        },
                    ))),
                }));
            }
        }
        // One pass groups every declaration by name, so the
        // duplicate check is a map lookup per declaration, not a pairwise
        // comparison. Each group's declarations stay in declaration order,
        // functions first. FR-104/FR-109: state clauses and functions share
        // one selection namespace, so a clause named like another clause or
        // a function refuses at every declaration of the name.
        let mut by_name: BTreeMap<&str, Vec<Location>> = BTreeMap::new();
        for (index, function) in self_functions.iter().enumerate() {
            by_name
                .entry(function.name.as_str())
                .or_default()
                .push(body_location(index, &function.name));
        }
        for (index, clause) in self_state_clauses.iter().enumerate() {
            by_name
                .entry(clause.name.as_str())
                .or_default()
                .push(clause_location(index, &clause.name));
        }
        let declarations = self_functions
            .iter()
            .enumerate()
            .map(|(index, function)| (function.name.as_str(), body_location(index, &function.name)))
            .chain(
                self_state_clauses
                    .iter()
                    .enumerate()
                    .map(|(index, clause)| {
                        (clause.name.as_str(), clause_location(index, &clause.name))
                    }),
            );
        for (name, location) in declarations {
            let loci = by_name.get(name).map_or(&[][..], Vec::as_slice);
            if loci.len() > 1 {
                refusals.push(SemanticCheckRefusal {
                    location,
                    cause: Box::new(CheckCause::AmbiguousName {
                        name: name.to_owned(),
                        loci: loci.to_vec(),
                    }),
                });
            }
        }
        // FR-488: a function parameter in the reserved slot form is refused
        // at the parameter's own identifier.
        for (index, function) in self_functions.iter().enumerate() {
            let spans = function.parameter_spans();
            for (position, (name, _)) in function.parameters.iter().enumerate() {
                let identifier = spans
                    .and_then(|spans| spans.get(position))
                    .and_then(|span| {
                        Some(fsl_foundation::Span {
                            start: span.start,
                            end: span.start.checked_add(name.len())?,
                        })
                    });
                refusals.extend(reserved_slot_refusal(
                    name,
                    identifier,
                    &body_location(index, &function.name),
                ));
            }
        }
        if !refusals.is_empty() {
            return Err(refusals);
        }
        if let Some(name) = self_execution_point_keys.iter().find(|name| {
            !self_state_clauses
                .iter()
                .any(|clause| &clause.name == *name)
        }) {
            return Err(vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::MissingName(name.clone())),
            }]);
        }
        // Every declared signature is resolved against the package `Scope`
        // before dispatch validation, which compares resolved types.
        let complete_value = self_function_selections
            .values()
            .any(state_clause::is_complete_value)
            || self_state_clauses
                .iter()
                .any(|clause| state_clause::is_complete_value(&clause.selection));
        // Model intake currently admits only `filament.model.complete/v1`.
        // Carry that selection into S3 so the inherited-edge rule is
        // confined to a package with an admitted model.
        let complete_model = !self_models.is_empty();
        let package_unit_ids = self_model_spellings.package_unit_ids();
        let scope = Scope::new(
            self_types,
            self_operations,
            self_enums,
            self_aliases,
            self_model_operations,
            self_ieee_profile,
            self_dispatch_operations,
        )
        .with_variant_types(self_variant_types)
        .with_untyped_members(self_untyped_members)
        .with_model_spellings(self_model_spellings)
        .with_source_owners(self_source_owners.clone())
        .with_primary_source(self_source.clone())
        .with_type_argument_aliases(
            self_unit_alias_names.clone(),
            self_model_type_aliases.clone(),
        )
        .with_model_records(self_model_records)
        .with_unit_bounds(&self_models)
        .with_relationships(self_relationships)
        .with_imports(self_imports)
        .with_integer_division(self_integer_division)
        .with_complete_value(complete_value)
        .with_decimal_literal_limits(self_decimal_literal_limits)
        .with_known_populations(refinement::population_names(&self_models))
        .with_clock_places(&self_models)
        .with_clock_place_keys(&self_models, &self_time_sources, &self_package_name)
        .with_clock_reading(
            self_clock_reading
                .iter()
                .map(|declaration| declaration.function.name.clone())
                .collect(),
        )
        .with_history_names(refinement::history_names(&self_refinements))
        .with_complete_model(complete_model)
        .with_model_ports(
            self_models
                .iter()
                .flat_map(AdmittedModel::port_roles)
                .collect(),
        )
        .with_declared_units(&self_units)
        .with_protocols(
            self_protocols
                .iter()
                .map(|protocol| protocol.name.name.as_str()),
        );
        let model_selected = crate::value::layer::HeaderLayer::closure(&self_header_layers)
            .contains(&crate::value::layer::HeaderLayer::ModelComplete);
        let mut model_context_calls = Vec::new();
        if model_selected {
            for clause in &self_state_clauses {
                model_context_calls.extend(layer::called_functions(&clause.body));
            }
            for clause in &self_operation_clauses {
                model_context_calls.extend(layer::called_functions(&clause.clause.expression));
            }
            for temporal in &self_temporal_clauses {
                add_temporal_model_calls(&temporal.form, &mut model_context_calls);
            }
            for claim in &self_state_graph_claims {
                let mut include_predicate = |predicate: &fsl_forms::StateGraphPredicateForm| {
                    for operand in &predicate.operands {
                        model_context_calls.extend(layer::called_functions(&operand.expression));
                    }
                    for scope in &predicate.scopes {
                        for (_, value) in scope {
                            model_context_calls.extend(layer::called_functions(&value.expression));
                        }
                    }
                };
                match &claim.form.kind {
                    fsl_forms::StateGraphClaimKind::Possible { target } => {
                        include_predicate(target);
                    }
                    fsl_forms::StateGraphClaimKind::AlwaysPossible { from, target } => {
                        if let Some(from) = from {
                            include_predicate(from);
                        }
                        include_predicate(target);
                    }
                    fsl_forms::StateGraphClaimKind::UniquePath { from, to } => {
                        include_predicate(from);
                        include_predicate(to);
                    }
                }
            }
            for invariant in &self_type_invariants {
                model_context_calls
                    .extend(layer::called_functions(&invariant.invariant.expression));
            }
            for terminal in &self_terminals {
                if let terminal::TerminalClauseKind::When { predicate, .. } = &terminal.kind {
                    model_context_calls.extend(layer::called_functions(&predicate.expression));
                }
            }
            for claim in &self_hybrid_claims {
                add_temporal_model_calls(&claim.form, &mut model_context_calls);
            }
            for hybrid in &self_hybrids {
                if let Some(initial) = &hybrid.form.initial {
                    for entry in &initial.entries {
                        model_context_calls
                            .extend(layer::called_functions(&entry.condition.expression));
                    }
                }
                for mode in &hybrid.form.modes {
                    model_context_calls.extend(layer::called_functions(&mode.invariant.expression));
                    for equation in &mode.equations {
                        model_context_calls
                            .extend(layer::called_functions(&equation.rate.expression));
                    }
                    for transition in &mode.transitions {
                        model_context_calls
                            .extend(layer::called_functions(&transition.guard.expression));
                        model_context_calls
                            .extend(layer::called_functions(&transition.reset.expression));
                    }
                }
            }
            for declaration in &self_probabilistic {
                match declaration {
                    ProbabilisticDeclaration::Random(random) => {
                        for value in &random.support {
                            model_context_calls
                                .extend(layer::called_functions(&value.value.expression));
                        }
                    }
                    ProbabilisticDeclaration::Reward(reward) => {
                        model_context_calls
                            .extend(layer::called_functions(&reward.expression.expression));
                    }
                    ProbabilisticDeclaration::Claim(claim) => {
                        add_activation_model_calls(&claim.activation, &mut model_context_calls);
                        add_probabilistic_body_model_calls(&claim.body, &mut model_context_calls);
                    }
                    ProbabilisticDeclaration::Delay(_) | ProbabilisticDeclaration::Workload(_) => {}
                }
            }
            for hyper in &self_hyper_clauses {
                match hyper {
                    HyperDeclaration::Behaviours(form) => {
                        if let Some(matched) = &form.match_block {
                            model_context_calls
                                .extend(layer::called_functions(&matched.expression));
                        }
                        add_temporal_formula_model_calls(&form.body, &mut model_context_calls);
                    }
                    HyperDeclaration::Finite(form) => {
                        model_context_calls.extend(layer::called_functions(&form.body.expression));
                    }
                    HyperDeclaration::Relation(form) => {
                        model_context_calls.extend(layer::called_functions(&form.body.expression));
                    }
                }
            }
            for refinement in &self_refinements {
                for row in &refinement.form.rows {
                    match row {
                        fsl_forms::RefinementRowForm::Object(row) => {
                            for field in &row.fields {
                                model_context_calls
                                    .extend(layer::called_functions(&field.value.expression));
                            }
                        }
                        fsl_forms::RefinementRowForm::History(row) => {
                            for update in &row.updates {
                                model_context_calls
                                    .extend(layer::called_functions(&update.value.expression));
                            }
                        }
                        fsl_forms::RefinementRowForm::Population(_)
                        | fsl_forms::RefinementRowForm::Step(_)
                        | fsl_forms::RefinementRowForm::Fairness(_) => {}
                    }
                }
            }
        }
        let function_indices: std::collections::BTreeMap<_, _> = self_functions
            .iter()
            .enumerate()
            .map(|(index, function)| (function.name.as_str(), index))
            .collect();
        let mut model_function_bodies = vec![false; self_functions.len()];
        // Operation bodies and their synthesized precondition functions are
        // model-family declarations even when no ordinary named function
        // calls them. They can read model populations just like clauses
        // reached from a model-context function.
        for index in self_model_clauses.keys() {
            if let Some(model_function) = model_function_bodies.get_mut(*index) {
                *model_function = true;
            }
        }
        while let Some(name) = model_context_calls.pop() {
            let Some(index) = function_indices.get(name.as_str()).copied() else {
                continue;
            };
            if model_function_bodies[index] {
                continue;
            }
            model_function_bodies[index] = true;
            model_context_calls.extend(layer::called_functions(&self_functions[index].body));
        }
        let symmetric_objects = self_models
            .iter()
            .flat_map(|model| {
                model.symmetric_object_types(|sub, sup| scope.types().conforms(sub, sup))
            })
            .collect();
        let scope = scope.with_symmetric_objects(symmetric_objects);
        let dispatch_tables = self_dispatch_tables;
        if let Some(index) = self_resolved_signatures.first_out_of_range(self_functions.len()) {
            return Err(vec![invalid_dispatch(
                root(Origin::Expression),
                InvalidDispatchDeclaration::ResolvedSignatureOutOfRange { index },
            )]);
        }
        let mut signatures: Vec<Signature> = Vec::with_capacity(self_functions.len());
        for (index, function) in self_functions.iter().enumerate() {
            let location = body_location(index, &function.name);
            let resolved = match self_resolved_signatures.get(index) {
                // `check::checked_dispatch`'s synthesized clauses: already
                // resolved from a model signature, never rendered back into
                // syntax (see that module's own doc).
                Some((parameters, result)) => Ok((parameters.clone(), result.clone())),
                None => resolve_signature(&scope, function, &location),
            };
            match resolved {
                Ok((parameters, result)) => signatures.push(Signature {
                    name: function.name.clone(),
                    parameters,
                    result,
                    callable_by_name: function.callable_by_name(),
                }),
                Err(mut function_refusals) => refusals.append(&mut function_refusals),
            }
        }
        if !refusals.is_empty() {
            return Err(refusals);
        }
        let signature_bounds: BTreeMap<String, check::SignatureBounds> = self_functions
            .iter()
            .map(|function| {
                let bounds = check::SignatureBounds {
                    parameters: function
                        .parameters
                        .iter()
                        .map(|(_, form)| scope.form_bounds(form))
                        .collect(),
                    result: scope.form_bounds(&function.result),
                };
                (function.name.clone(), bounds)
            })
            .collect();
        let mut scope = scope.with_signature_bounds(signature_bounds);
        let has_ieee_literal = self_functions.iter().any(|function| {
            function.body.contains_ieee_literal()
                || function
                    .measure
                    .as_ref()
                    .is_some_and(fsl_forms::Expression::contains_ieee_literal)
        }) || self_state_clauses
            .iter()
            .any(|clause| clause.body.contains_ieee_literal())
            || self_temporal_clauses
                .iter()
                .any(temporal_clause::TemporalDeclaration::has_ieee_literal)
            || self_hyper_clauses
                .iter()
                .any(hyper_clause::declaration_has_ieee_literal)
            || self_synthesis_forms.iter().any(|form| {
                form.objective.as_ref().is_some_and(|objective| {
                    objective.expression.expression.contains_ieee_literal()
                }) || form.satisfies.expression.contains_ieee_literal()
            });
        scope
            .select_declared_ieee_profile(&signatures, has_ieee_literal)
            .map_err(|refusal| vec![refusal])?;
        let signatures = Signatures::new(signatures);
        let (checked_syntheses, synthesis_nodes) = synthesis::check_forms(
            &self_synthesis_forms,
            synthesis::SynthesisCheckContext {
                scope: &scope,
                signatures: &signatures,
                source: &self_source,
                source_owners: &self_source_owners,
                package_name: &self_package_name,
                profile_selections: &self_profile_selections,
                models: &self_models,
                hybrid_models: &self_hybrids
                    .iter()
                    .map(|declaration| declaration.form.name.name.clone())
                    .collect(),
                probabilistic: &self_probabilistic,
                time_sources: &self_time_sources,
                hybrids: &self_hybrids,
                dispatch_tables: &dispatch_tables,
                sealing_meter: &mut contract_meter,
                limits,
            },
        )?;
        let mut seen_operations = std::collections::BTreeSet::new();
        for operation in &scope.dispatch_operations {
            if !seen_operations.insert((operation.receiver_type.clone(), operation.member.clone()))
            {
                refusals.push(invalid_dispatch(
                    root(Origin::Expression),
                    InvalidDispatchDeclaration::DuplicateOperation {
                        receiver_type: operation.receiver_type.clone(),
                        member: operation.member.clone(),
                    },
                ));
            }
        }
        if !refusals.is_empty() {
            return Err(refusals);
        }
        for operation in &scope.dispatch_operations {
            let Some(table) = dispatch_tables.get(operation.table) else {
                refusals.push(invalid_dispatch(
                    root(Origin::Expression),
                    InvalidDispatchDeclaration::TableOutOfRange {
                        member: operation.member.clone(),
                        table: operation.table,
                    },
                ));
                continue;
            };
            for (_, candidate) in table.entries() {
                if let Err(refusal) = validate_dispatch_function(
                    signatures.as_slice(),
                    candidate.body,
                    &operation.parameters,
                    &operation.result,
                    DispatchFunctionRole::Body,
                ) {
                    refusals.push(refusal);
                }
                if let Some(precondition) = candidate.precondition {
                    if let Err(refusal) = validate_dispatch_function(
                        signatures.as_slice(),
                        precondition,
                        &operation.parameters,
                        &ValueType::Boolean,
                        DispatchFunctionRole::Precondition,
                    ) {
                        refusals.push(refusal);
                    }
                }
                for &clause in &candidate.precondition_clauses {
                    if let Err(refusal) = validate_dispatch_function(
                        signatures.as_slice(),
                        clause,
                        &operation.parameters,
                        &ValueType::Boolean,
                        DispatchFunctionRole::PreconditionClause,
                    ) {
                        refusals.push(refusal);
                    }
                }
            }
        }
        if !refusals.is_empty() {
            return Err(refusals);
        }
        let source = self_source;
        let package_name = self_package_name;
        let mut type_spans = self_declared_type_spans;
        for (index, equivalence) in self_dimension_equivalences.iter().enumerate() {
            type_spans.insert(lowering::equivalence_origin(index), equivalence.span);
        }
        for refinement in &self_refinements {
            type_spans.insert(
                refinement_origin(&refinement.form.name.name),
                refinement.form.span,
            );
        }
        for (index, source) in self_time_sources.iter().enumerate() {
            type_spans.insert(time_source_origin(index), source.span);
            if let Some(span) = source.tick_operation_span {
                type_spans.insert(time_operation_origin(index), span);
            }
        }
        let mut site_spans = self_declared_site_spans;
        let synthesized_spans = self_synthesized_spans;
        let clause_declaration_spans = self_clause_declaration_spans;
        let embedding = self_embedding;
        let form_spans = self_functions
            .iter()
            .map(|function| function.spans().cloned())
            .collect();
        let function_parameter_spans: Vec<_> = self_functions
            .iter()
            .map(|function| function.parameter_spans().map(<[_]>::to_vec))
            .collect();
        let owner = node_key::SourceOwner::from(&source);
        let source_owners: BTreeMap<String, node_key::SourceOwner> = self_source_owners
            .iter()
            .map(|(name, source)| (name.clone(), node_key::SourceOwner::from(source)))
            .collect();
        let protocol_profile = self_protocol_profile;
        let header_layers = self_header_layers;
        let source_object_identity_fields = self_source_object_identity_fields;
        let source_packages: Vec<_> = self_models
            .iter()
            .filter_map(|model| model.source_package().cloned())
            .collect();
        let mut held_extensions: Vec<_> = self_held_extensions.iter().collect();
        held_extensions.sort_by(|a, b| {
            let (a, b) = (a.definition(), b.definition());
            (a.authority(), a.identity()).cmp(&(b.authority(), b.identity()))
        });
        let extension_selections: Vec<_> = held_extensions
            .iter()
            .map(|held| held.definition().clone())
            .collect();
        let extension_definitions: Vec<_> = held_extensions
            .iter()
            .map(|held| held.checked_definition().clone())
            .collect();
        let models = self_models;
        let operation_effects = checked_model_operation_effects(&models, &source);
        let model_inputs = self_model_inputs;
        let model_versions = model_inputs
            .as_ref()
            .map(|(_, versions, _)| versions.clone())
            .unwrap_or_default();
        let mut pending_types = self_pending_types.map(|staged| std::cell::RefCell::new(staged.0));
        let (model_objects, object_types) = model_object_tables(&models);
        let (model_owners, owner_types) = model_owner_tables(&models);
        let model_non_owners = model_non_owner_tables(&models);
        let model_names = abstraction::model_names(&models);
        // FSpec FR-490: the model alias of each temporal clause's subject, and
        // the unit's `predicate` declarations.
        let temporal_subject_aliases: BTreeMap<String, String> = self_temporal_clauses
            .iter()
            .filter_map(|clause| {
                Some((
                    clause.form.name.name.clone(),
                    FslCheckedGraph::subject_alias_of(&clause.form.over.value_type.head)?,
                ))
            })
            .collect();
        let predicate_names: std::collections::BTreeSet<String> = self_functions
            .iter()
            .filter(|function| function.kind() == fsl_forms::DeclarationKind::Predicate)
            .map(|function| function.name.clone())
            .collect();
        let model_populations = model_population_tables(&models);
        let population_bounds = checked_population_bounds(&models);
        let population_keys = population_key_table(&models);
        let protocol_population_types = models
            .iter()
            .flat_map(AdmittedModel::named_populations)
            .filter_map(|population| {
                let node = crate::model::key::population_node_key(population.key).ok()?;
                Some((node, (population.key.clone(), population.members)))
            })
            .collect();
        let declaration_keys = models
            .iter()
            .flat_map(AdmittedModel::record_keys)
            .cloned()
            .collect();
        let object_nodes = object_types
            .keys()
            .chain(owner_types.keys())
            .filter_map(|declaration| {
                models
                    .iter()
                    .find_map(|model| model.model_node_key(declaration))
                    .map(|node| (declaration.clone(), node))
            })
            .collect();
        // FR-094 (ADR-013 O-01): a selection is the identity alone, so aliases
        // that admit one package share its selection; two different admitted
        // packages under one identity refuse.
        let mut admitted_by_identity: BTreeMap<String, &AdmittedModel> = BTreeMap::new();
        let mut selections_by_identity = BTreeMap::new();
        for model in &models {
            // The synthetic source package supplies checked object and
            // operation declarations; it is not a domain model selection.
            if model.alias() == Some("") {
                continue;
            }
            let selection = model.selection();
            if let Some(existing) = admitted_by_identity.get(&selection.identity) {
                if !existing.same_package(model) {
                    return Err(vec![SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::DuplicateModelSelection(selection.identity.clone()),
                        ))),
                    }]);
                }
            } else {
                admitted_by_identity.insert(selection.identity.clone(), model);
                selections_by_identity.insert(selection.identity.clone(), selection.clone());
            }
        }
        let model_selections: Vec<_> = selections_by_identity.into_values().collect();
        // FR-094 (ADR-013 O-01): aliases that select one package version
        // share one model root; conflicting versions of one identity refuse.
        // FSpec FR-322 `model_root`: one key per selection, from the check's
        // identity limits, shared by the refinement headers and the emitter.
        let mut model_roots = Vec::with_capacity(model_selections.len());
        for selection in &model_selections {
            match model_root_key(selection) {
                Ok(key) => model_roots.push(key),
                Err(fault) => {
                    return Err(vec![SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::ModelRootKey(fault.to_string()),
                        ))),
                    }]);
                }
            }
        }
        let model_root_locations = model_selections
            .iter()
            .map(|selection| {
                let alias = admitted_by_identity
                    .get(&selection.identity)
                    .and_then(|model| model.alias())
                    .unwrap_or(&selection.identity);
                Location::root(Origin::TypeDeclaration {
                    name: alias.to_owned(),
                })
            })
            .collect();
        if let Some((&index, _)) = self_model_clauses.range(self_functions.len()..).next() {
            return Err(vec![invalid_dispatch(
                root(Origin::Expression),
                InvalidDispatchDeclaration::ModelClauseOutOfRange { index },
            )]);
        }
        let model_clauses = self_model_clauses;
        let operation_bodies = checked_model_operation_bodies(&models, &model_clauses, &source);
        // FR-094: the object type `T` of each `Population<T>[N]` parameter,
        // from its resolved type form (the checked type carries only `N`).
        let mut population_targets: Vec<Vec<Option<filament_exact::EffectiveId>>> =
            Vec::with_capacity(self_functions.len());
        // The object type `T` of a `Population<T>[N]` result, likewise.
        let mut result_population_targets: Vec<Option<filament_exact::EffectiveId>> =
            Vec::with_capacity(self_functions.len());
        for (index, function) in self_functions.iter().enumerate() {
            let location = body_location(index, &function.name);
            let mut targets = Vec::with_capacity(function.parameters.len());
            for (_, form) in &function.parameters {
                match type_form::population_target(
                    &scope.for_declaration(&function.name),
                    form,
                    &location,
                ) {
                    Ok(target) => targets.push(target),
                    Err(refusal) => refusals.push(refusal),
                }
            }
            population_targets.push(targets);
            match type_form::population_target(
                &scope.for_declaration(&function.name),
                &function.result,
                &location,
            ) {
                Ok(target) => result_population_targets.push(target),
                Err(refusal) => {
                    refusals.push(refusal);
                    result_population_targets.push(None);
                }
            }
        }
        if !refusals.is_empty() {
            return Err(refusals);
        }
        let mut drafts: Vec<(
            Signature,
            family::CheckedDeclarationBody,
            fsl_forms::DeclarationKind,
        )> = Vec::with_capacity(self_functions.len());
        // ADR-012 §13.5, ADR-011 E7: every admitted declaration's claims,
        // read from the contract's `Checked` value before it is unpacked
        // into `drafts` below, and keyed by occurrence once lowering has
        // recorded every occurrence (`requirements`, below).
        let mut claims: Vec<claims::ValueClaim> = Vec::new();
        // Identity, the real typing/definedness verdict and one
        // success diagnostic are all produced through one call into the
        // checked-family contract's own `check` hook
        // (`family::ValueFunctionFamily::check`) -- not, as before this
        // ticket, identity alone through the contract with the real
        // typing/definedness verdict made separately by a `Typer` this loop
        // constructed and drove directly on the side. `check` itself now
        // calls `family::check_declaration_body`; this loop calls the
        // contract exactly once per declaration and reaches that verdict
        // only through it. Termination stays below, over every declaration's
        // own `calls` this loop collects: see `check_declaration_body`'s
        // own doc for why that one part cannot move the same way.
        // ADR-013 O-14/C-26: every admitted enum declaration becomes a
        // `CheckedTypeNode::Sum` identified by its `AdmittedEnumDeclaration::key()`,
        // and every admitted composite (below, once lowering has keyed it)
        // a `CheckedTypeNode::Composite` identified by its FR-092 key.
        // FR-092-AC-12: a declared composite's checked type node takes its
        // FR-092 key, which `check` mints below, and carries the caller's
        // handle as the declaration's kernel key.
        // Collected unordered and ranked once below ([`key_order`]), so no
        // insertion compares node keys.
        let mut type_nodes = Vec::new();
        for enum_binding in scope.enums() {
            let node = enum_binding.declaration.key();
            // Every case name here was already validated as
            // `^[A-Za-z_][A-Za-z0-9_]*$` and checked distinct from its
            // siblings when this `EnumBinding`'s own `AdmittedEnumDeclaration`/
            // `EnumMemberPreimage` were admitted (`value/enumeration.rs`'s
            // `EnumDeclarationPreimage::from_json`/`AdmittedEnumDeclaration::
            // admit_member`) -- an `EnumBinding` reaching `check` at all
            // already carries that guarantee, so re-deriving an
            // `Identifier`/`SumVariants` here cannot fail in production.
            // PR #300 review round 2 (HIGH-2): `expect` rather than a
            // silent `continue`/skip, so a genuine violation of that
            // upstream invariant is loud, not a quietly missing checked
            // type node (the review's own "or `expect`, if truly
            // unreachable" alternative for this exact site).
            let variants: Vec<identity::SumVariant> = enum_binding
                .members
                .iter()
                .map(|member| {
                    Identifier::new(member.case().to_owned())
                        .map(identity::SumVariant::new)
                        .expect(
                            "an EnumBinding's own AdmittedEnumDeclaration/EnumMemberPreimage \
                             admission already validated every case name as an \
                             identifier before this declaration ever reached `check`",
                        )
                })
                .collect();
            let variants = identity::SumVariants::new(
                variants,
                enum_binding.declaration.declaration().is_ordered(),
            )
            .expect(
                "an EnumBinding's own AdmittedEnumDeclaration admission already refuses two \
                 members sharing one declared case name, and already refuses an \
                 unordered declaration whose members are not sorted by case, before \
                 this declaration ever reaches `check`",
            );
            type_nodes.push((
                node.clone(),
                identity::CheckedTypeNode::Sum { node, variants },
            ));
        }
        // `node_count` reads the same `CheckingLimits.nodes()` the `Typer`
        // below honors: it is the ceiling claim classification walks under,
        // not a stage-entry check. `Typer`'s counter (seeded from
        // `nodes_used` below) accumulates across every declaration in the
        // package against that bound and stops at the node whose entry
        // crosses it. `input_bytes` reads `CheckingLimits`' own dedicated
        // knob (`with_input_bytes`). `work_budget` has no `StageLimits`
        // field at all (PR #302 review finding 3): it is charged against
        // `contract_meter`'s own `work_units` bound instead, read from
        // `CheckingLimits::work_budget`. All three are NFR-011's finite
        // defaults unless a caller sets them. The mechanism is real
        // (`CheckContext::check_input_bytes` and a `cx.meter` charge for
        // `work_budget`) and is exercised directly against tight fixtures in
        // `fsl-eval/src/value/expression/family.rs`'s `family_contract_tests`.
        let contract_limits = crate::family::StageLimits {
            input_bytes: limits.input_bytes(),
            node_count: limits.nodes(),
        };
        // FR-319: a body's equality over a union is typed against the sealed
        // declaration, so each union is sealed under the node id of its type
        // node before any body is typed. A union's type closure needs no
        // body: a throwaway lowering over the declarations keys it. The
        // lowering below keys the same content, so it reaches the same ids.
        {
            let mut sealing_meter =
                filament_exact::Meter::new(contract_meter_limits).with_cancel(cancel.clone());
            let mut sealing_occurrences = family::OccurrenceMap::default();
            let mut sealing = lowering::Lowering::new_with_source_owners(
                &scope,
                &owner,
                &source_owners,
                &models,
                &dispatch_tables,
                scope.types().units().clone(),
                protocol_profile.as_ref(),
                0,
                &mut sealing_occurrences,
                &mut sealing_meter,
                &package_name,
            );
            let mut sealed_refusals = Vec::new();
            for declaration in scope.types().composites() {
                if matches!(
                    declaration.shape(),
                    filament_semantic_value::declaration::CompositeShape::Union(_)
                ) {
                    if let Err(refusal) = sealing.composite_node(declaration.key()) {
                        sealed_refusals.push(refusal);
                    }
                }
            }
            let nodes = sealing
                .finish(&lowering::generated_location())
                .map_err(|refusal| vec![refusal])?
                .composites;
            if !sealed_refusals.is_empty() {
                return Err(sealed_refusals);
            }
            if let Err(refusal) = scope.seal_unions(&nodes) {
                return Err(vec![refusal]);
            }
        }
        let mut contract_diagnostics = crate::family::DiagnosticSink::default();
        let mut contract_scopes = crate::family::ScopeStack::default();
        // PR #303 review round 3, finding F1: the running total of
        // `Expression` nodes every declaration admitted so far in this
        // package has consumed -- this loop's own state, read by each
        // iteration's `ValueDeclarations::nodes_used` and advanced from each
        // admitted declaration's own `CheckedDeclarationBody::nodes_used`,
        // restoring `CheckingLimits::new`'s documented, package-wide `nodes`
        // bound (see `check::family::check_declaration_body`'s own doc for
        // why this, not a `Cell` or a second call, is the mechanism).
        // The synthesis claim bodies are checked first and count against the
        // same package-wide bound (FR-255-AC-54).
        let mut nodes_used = seed_nodes_used(synthesis_nodes);
        // FR-218 "Requirements": each function's name and keyword, which a
        // `requires temporal` name that resolves to it names.
        let function_kinds: Vec<_> = self_functions
            .iter()
            .map(|function| (function.name.clone(), function.kind()))
            .collect();
        // FR-447: the bodies a hybrid term's calls are validated against,
        // kept before the function loop consumes the declarations.
        let hybrid_bodies: Vec<fsl_forms::Expression> =
            if self_hybrids.is_empty() && self_hybrid_claims.is_empty() {
                Vec::new()
            } else {
                self_functions
                    .iter()
                    .map(|function| function.body.clone())
                    .collect()
            };
        // FR-952: a declared clause function is checked under `Linked`
        // whatever the requested mode; a function body, an operation `body`
        // clause function included, under the requested mode.
        let function_check_modes: BTreeMap<usize, CheckMode> = (0..self_functions.len())
            .map(|index| {
                let declared_clause = model_clauses
                    .get(&index)
                    .is_some_and(|clause| clause.kind != fsl_forms::DeclaredClauseKind::Body);
                (
                    index,
                    if declared_clause {
                        CheckMode::Linked
                    } else {
                        self_function_modes
                            .get(&self_functions[index].name)
                            .copied()
                            .unwrap_or(mode)
                    },
                )
            })
            .collect();
        for (index, function) in self_functions.into_iter().enumerate() {
            // FR-092 "Function nodes": the kind travels with the draft to
            // lowering, which keys a predicate's node `predicate`.
            let kind = function.kind();
            let location = body_location(index, &function.name);
            let measure_location = root(Origin::Measure {
                function: function.name.clone(),
                index,
            });
            let declarations = family::ValueDeclarations {
                scope: &scope,
                signatures: &signatures,
                own_signature: &signatures.as_slice()[index],
                dispatch_tables: &dispatch_tables,
                checking_limits: limits,
                complete_value: self_function_selections
                    .get(&index)
                    .is_some_and(state_clause::is_complete_value),
                mode: function_check_modes.get(&index).copied().unwrap_or(mode),
                model_scope: model_function_bodies
                    .get(index)
                    .copied()
                    .unwrap_or(false)
                    .then(|| {
                        check::NamedScope::of(
                            &models,
                            &scope,
                            self_function_sources.get(&index).and_then(Option::as_ref),
                        )
                    }),
                // A model operation in the body selects the model family's
                // typing for that body, whether the function's declared
                // profile is value-complete or model-complete.
                derived_model_family: model_function_bodies.get(index).copied().unwrap_or(false),
                location: &location,
                measure_location: &measure_location,
                nodes_used,
                source_owner: self_function_sources.get(&index).cloned().flatten(),
                regions: Some(&regions),
                cancel: Some(cancel),
            };
            let mut contract_cx = crate::family::CheckContext::new(
                &declarations,
                contract_limits,
                &mut contract_meter,
                &mut contract_diagnostics,
                &mut contract_scopes,
            );
            match family::ValueFunctionFamily::check(&function, &mut contract_cx) {
                Ok(staged) => {
                    // The real typing/definedness verdict travels out
                    // through `Staged::into_value` itself (a `CheckedDeclaration`
                    // carrying both the minted identity and the real checked
                    // body -- PR #303 review, finding N3), not a side
                    // channel: no `.expect(...)` unwrap of a slot `check`
                    // might not have filled.
                    let checked = staged.into_value();
                    nodes_used = checked.body.nodes_used;
                    if let Some(refusal) = layer::typed_equalities(
                        &checked.body.body,
                        self_function_selections.get(&index),
                        scope.types(),
                        function.spans().map(|spans| &spans.body),
                    )
                    .or_else(|| {
                        layer::typed_equalities(
                            checked.body.measure.as_ref()?,
                            self_function_selections.get(&index),
                            scope.types(),
                            function.spans().and_then(|spans| spans.measure.as_ref()),
                        )
                    }) {
                        refusals.push(refusal);
                        continue;
                    }
                    // ADR-012 §13.5: read this declaration's claims before
                    // `checked` is unpacked below.
                    claims.extend(
                        family::ValueFunctionFamily::requirements(&checked)
                            .into_iter()
                            .map(|claim| claim.owned_by(&function.name)),
                    );
                    drafts.push((signatures.as_slice()[index].clone(), checked.body, kind));
                }
                // NFR-011: a reached stage limit stops checking.
                Err(StageFailure::Limit(limit)) => {
                    refusals.push(SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(limit_cause(&limit)),
                    });
                    return Err(refusals);
                }
                Err(StageFailure::LimitWithPayload(limit, _)) => {
                    refusals.push(SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(limit_cause(&limit)),
                    });
                    return Err(refusals);
                }
                Err(StageFailure::Cancelled(_)) => return Err(refusals),
                Err(StageFailure::Fault(fault)) => {
                    refusals.push(SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                            fault,
                        )))),
                    });
                    return Err(refusals);
                }
                Err(StageFailure::Refused(refusal)) => {
                    let exhausted =
                        matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                    refusals.push(refusal);
                    if exhausted {
                        return Err(refusals);
                    }
                }
                Err(StageFailure::RefusedWithPayload(refusal, _)) => {
                    let exhausted =
                        matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                    refusals.push(*refusal);
                    if exhausted {
                        return Err(refusals);
                    }
                }
            }
        }
        if !refusals.is_empty() {
            // FR-136-AC-11: the function gate stops the unit before its
            // protocol clauses, but it does not suppress model-only
            // refinement refusals. Check every refinement in source order
            // without clause views; abstract protocol resolution and
            // protocol coverage remain deferred.
            let declared_refinements: std::collections::BTreeSet<&str> = self_refinements
                .iter()
                .map(|refinement| refinement.form.name.name.as_str())
                .collect();
            let internal_lists = refinement::ParsedLists::parse(
                self_refinement_internals.as_ref(),
                &declared_refinements,
            );
            for (owner, defect) in &internal_lists.defects {
                refusals.push(SemanticCheckRefusal {
                    location: Location::root(Origin::Expression),
                    cause: Box::new(CheckCause::Refinement(Edge::new(RefinementRefusal {
                        refinement: owner.clone().unwrap_or_default(),
                        span: fsl_foundation::Span { start: 0, end: 0 },
                        cause: RefinementCause::InternalList(defect.clone()),
                    }))),
                });
            }
            for refinement in &self_refinements {
                let location = Location::root(Origin::Expression);
                let declarations = state_clause::ClauseDeclarations {
                    unit: None,
                    scope: &scope,
                    signatures: &signatures,
                    dispatch_tables: &dispatch_tables,
                    models: &models,
                    checking_limits: limits,
                    location: &location,
                    nodes_used,
                    cancel: Some(cancel),
                    staged: None,
                    preconditions: &[],
                };
                let mut contract_cx = crate::family::CheckContext::new(
                    &declarations,
                    contract_limits,
                    &mut contract_meter,
                    &mut contract_diagnostics,
                    &mut contract_scopes,
                )
                .with_source_owner(self_source_owners.get(&refinement.form.name.name).cloned());
                let env = refinement::RefinementEnv {
                    support: self_refinement_support,
                    lists: &internal_lists,
                    protocols: &[],
                    defer_abstract_protocol_resolution: true,
                    clock_reading: &self_clock_reading,
                };
                let (checked, used) = refinement::check_refinement(
                    refinement,
                    &self_protocols,
                    &declarations,
                    &mut contract_cx,
                    &env,
                );
                nodes_used = used;
                let found = match checked {
                    refinement::RefinementCheck::Checked(_) => Vec::new(),
                    refinement::RefinementCheck::Protocol(pending) => pending.into_refusals(),
                    refinement::RefinementCheck::Refused(found) => found,
                };
                let stop = cancel.tripped().is_some()
                    || found.iter().any(|refusal| {
                        matches!(refusal.cause.unwrapped(), CheckCause::ResourceExhausted(_))
                    });
                refusals.extend(found);
                if stop {
                    break;
                }
            }
            return Err(refusals);
        }
        // FR-104: each state clause, checked through the `ProtocolClause`
        // family's own contract once every function signature is known (a
        // clause body may call a function), against the same package-wide
        // node total and contract meter.
        let state_clause_names: Vec<(String, fsl_foundation::Span)> = self_state_clauses
            .iter()
            .map(|clause| (clause.name.clone(), clause.name_span))
            .collect();
        let mut state_clause_forms = self_state_clauses;
        let mut typed_clauses: Vec<(usize, state_clause::TypedStateClause)> =
            Vec::with_capacity(state_clause_forms.len());
        // FR-185: every read of an operation parameter by a checked
        // precondition, so a read of a random parameter refuses.
        let mut precondition_reads = Vec::new();
        let clause_order: Vec<usize> = (0..state_clause_forms.len())
            .filter(|index| {
                state_clause_forms[*index].kind
                    == filament_semantic_value::temporal::StateClauseKind::Precondition
            })
            .chain((0..state_clause_forms.len()).filter(|index| {
                state_clause_forms[*index].kind
                    != filament_semantic_value::temporal::StateClauseKind::Precondition
            }))
            .collect();
        let mut clause_refusals: Vec<(usize, std::ops::Range<usize>)> = Vec::new();
        let loop_start = refusals.len();
        let mut stopped_at: Option<usize> = None;
        let redefinition_family = model_inputs
            .as_ref()
            .map_or_else(BTreeSet::new, |(selected, _, _)| {
                redefinition_family_keys(selected)
            });
        let mut operation_precondition_facts: BTreeMap<
            (
                filament_exact::EffectiveId,
                filament_checked::key::DeclarationKey,
            ),
            Vec<facts::CheckedFacts>,
        > = BTreeMap::new();
        for index in clause_order {
            if stopped_at.is_some_and(|stopped| index > stopped) {
                continue;
            }
            if stopped_at.is_some() && cancel.tripped().is_some() {
                continue;
            }
            let clause = &state_clause_forms[index];
            let refusals_before = refusals.len();
            'clause: {
                let location = clause_location(index, &clause.name);
                let preconditions = clause_preconditions(
                    clause.kind,
                    &clause.context,
                    clause.operation_key.as_ref(),
                    &redefinition_family,
                    &operation_precondition_facts,
                );
                let declarations = state_clause::ClauseDeclarations {
                    unit: self_source_owners.get(&format!("state_clause:{index}")),
                    scope: &scope,
                    signatures: &signatures,
                    dispatch_tables: &dispatch_tables,
                    models: &models,
                    checking_limits: limits,
                    location: &location,
                    nodes_used,
                    cancel: Some(cancel),
                    staged: pending_types.as_ref(),
                    preconditions,
                };
                let mut contract_cx = crate::family::CheckContext::new(
                    &declarations,
                    contract_limits,
                    &mut contract_meter,
                    &mut contract_diagnostics,
                    &mut contract_scopes,
                );
                match state_clause::ProtocolClauseFamily::check(clause, &mut contract_cx) {
                    Ok(staged) => {
                        let checked = staged.into_value();
                        nodes_used = checked.nodes_used;
                        if let Some(refusal) = layer::typed_equalities(
                            &checked.body,
                            Some(&clause.selection),
                            scope.types(),
                            Some(&clause.spans.body),
                        ) {
                            refusals.push(refusal);
                            break 'clause;
                        }
                        if let (
                            filament_semantic_value::temporal::StateClauseKind::Precondition,
                            Some(operation),
                        ) = (clause.kind, &clause.operation)
                        {
                            precondition_reads.extend(probabilistic::precondition_reads(
                                operation,
                                &checked.parameters,
                                checked.body.root(),
                                &probabilistic::PreconditionSite::Clause(clause.name.clone()),
                            ));
                        }
                        if let (
                            filament_semantic_value::temporal::StateClauseKind::Precondition,
                            Some(operation_key),
                        ) = (clause.kind, &clause.operation_key)
                        {
                            operation_precondition_facts
                                .entry((clause.context.clone(), operation_key.clone()))
                                .or_default()
                                .push(checked.facts.clone());
                        }
                        typed_clauses.push((index, checked));
                    }
                    Err(StageFailure::Limit(limit)) => {
                        refusals.push(SemanticCheckRefusal {
                            location,
                            cause: Box::new(limit_cause(&limit)),
                        });
                        if cancel.tripped().is_some() {
                            stopped_at = stopped_at_or(stopped_at, index);
                        }
                    }
                    Err(StageFailure::LimitWithPayload(limit, _)) => {
                        refusals.push(SemanticCheckRefusal {
                            location,
                            cause: Box::new(limit_cause(&limit)),
                        });
                        if cancel.tripped().is_some() {
                            stopped_at = stopped_at_or(stopped_at, index);
                        }
                    }
                    Err(StageFailure::Cancelled(_)) => {
                        stopped_at.get_or_insert(index);
                    }
                    Err(StageFailure::Fault(fault)) => {
                        refusals.push(SemanticCheckRefusal {
                            location: location.clone(),
                            cause: Box::new(CheckCause::InternalFault(Box::new(
                                KeyFault::StageFault(fault),
                            ))),
                        });
                        stopped_at = stopped_at_or(stopped_at, index);
                    }
                    Err(StageFailure::Refused(refusal)) => {
                        let exhausted =
                            matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                        refusals.push(refusal);
                        if exhausted {
                            stopped_at = stopped_at_or(stopped_at, index);
                        }
                    }
                    Err(StageFailure::RefusedWithPayload(refusal, _)) => {
                        let exhausted =
                            matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                        refusals.push(*refusal);
                        if exhausted {
                            stopped_at = stopped_at_or(stopped_at, index);
                        }
                    }
                }
            }
            clause_refusals.push((
                index,
                refusals_before - loop_start..refusals.len() - loop_start,
            ));
        }
        typed_clauses.sort_by_key(|(index, _)| *index);
        let mut typed_clauses: Vec<state_clause::TypedStateClause> =
            typed_clauses.into_iter().map(|(_, typed)| typed).collect();
        let clause_stage = refusals.split_off(loop_start);
        refusals.extend(refusals_in_source_order(
            clause_stage,
            clause_refusals,
            stopped_at,
        ));
        if stopped_at.is_some() {
            return Err(refusals);
        }
        // FR-103: each kept operation `requires`/`ensures`, checked as a
        // Boolean under the clause kind its position gives. A kept clause
        // adds no checked state clause, claim or requirement record: it
        // yields a refusal or nothing.
        let mut operation_clauses = Vec::with_capacity(self_operation_clauses.len());
        for clause in &self_operation_clauses {
            let location = clause.location();
            let declarations = state_clause::ClauseDeclarations {
                unit: None,
                scope: &scope,
                signatures: &signatures,
                dispatch_tables: &dispatch_tables,
                models: &models,
                checking_limits: limits,
                location: &location,
                nodes_used,
                cancel: Some(cancel),
                staged: None,
                preconditions: &[],
            };
            let mut contract_cx = crate::family::CheckContext::new(
                &declarations,
                contract_limits,
                &mut contract_meter,
                &mut contract_diagnostics,
                &mut contract_scopes,
            );
            match state_clause::check_operation_clause(clause, &declarations, &mut contract_cx) {
                Ok(checked) => {
                    nodes_used = checked.nodes_used;
                    if clause.clause.kind
                        == filament_semantic_value::location::OperationClauseKind::Requires
                    {
                        precondition_reads.extend(probabilistic::precondition_reads(
                            &clause.operation,
                            &checked.parameters,
                            checked.body.root(),
                            &probabilistic::PreconditionSite::Requires(clause.clause.position),
                        ));
                    }
                    operation_clauses.push(operation_clause::CheckedOperationClause::new(
                        clause, checked,
                    ));
                }
                Err(refusal) => {
                    let exhausted =
                        matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                    refusals.push(refusal);
                    if exhausted || cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        // FR-366: each type-level invariant, checked as a Boolean invariant
        // whose `self` is a value of its owner. A checked invariant adds no
        // declaration, claim or requirement record; its body is kept for
        // evaluation per value.
        let mut type_invariants = Vec::with_capacity(self_type_invariants.len());
        let mut type_invariant_carried = Vec::with_capacity(self_type_invariants.len());
        let function_bodies: Vec<&ir::CheckedBody> =
            drafts.iter().map(|(_, body, _)| &body.body).collect();
        for invariant in &self_type_invariants {
            type_spans.insert(
                lowering::type_invariant_site(&invariant.invariant.clause),
                invariant.span,
            );
            type_spans.insert(
                lowering::type_invariant_expression_site(&invariant.invariant.clause),
                invariant.span,
            );
            let location =
                lowering::type_invariant_expression_location(&invariant.invariant.clause);
            let declarations = state_clause::ClauseDeclarations {
                unit: None,
                scope: &scope,
                signatures: &signatures,
                dispatch_tables: &dispatch_tables,
                models: &models,
                checking_limits: limits,
                location: &location,
                nodes_used,
                cancel: Some(cancel),
                staged: None,
                preconditions: &[],
            };
            let mut contract_cx = crate::family::CheckContext::new(
                &declarations,
                contract_limits,
                &mut contract_meter,
                &mut contract_diagnostics,
                &mut contract_scopes,
            );
            match state_clause::check_type_invariant(
                invariant,
                &declarations,
                &function_bodies,
                &mut contract_cx,
            ) {
                Ok((checked, used)) => {
                    nodes_used = used;
                    type_invariants.push(checked);
                    type_invariant_carried.push(invariant.carried);
                }
                Err(refusal) => {
                    let exhausted = matches!(
                        refusal.type_invariant_cause(),
                        Some(CheckCause::ResourceExhausted(_))
                    );
                    refusals.push(refusal);
                    if exhausted || cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        let evaluator_type_invariants = type_invariants
            .iter()
            .map(CheckedTypeInvariant::evaluator_view)
            .collect();
        // FR-124: each `terminal` declaration, a `when` predicate checked as a
        // Boolean invariant (FR-104). A model with no declaration is checked
        // to `TerminalDeclaration::None`.
        let mut terminals = Vec::new();
        for (index, terminal) in self_terminals.iter().enumerate() {
            // FR-411: the declaration and its predicate are located at
            // declaration sites, so the emitted node's occurrences resolve.
            type_spans.insert(
                lowering::terminal_site(index, lowering::TerminalSite::Claim),
                terminal.span,
            );
            let location = lowering::terminal_location(index, lowering::TerminalSite::Predicate);
            if let terminal::TerminalClauseKind::When { predicate, .. } = &terminal.kind {
                site_spans.insert(
                    lowering::terminal_site(index, lowering::TerminalSite::Predicate),
                    predicate.spans.clone(),
                );
            }
            // STD-492: `terminal any` names no object type to hang its model
            // node on when the model declares none, so S4 would have no node
            // to write. Refused here until FSpec settles the node.
            if matches!(terminal.kind, terminal::TerminalClauseKind::Any)
                && !models.iter().any(|model| {
                    model.alias() == Some(terminal.model.as_str())
                        && model.selection().identity == terminal.package
                        && model.terminal_object().is_some()
                })
            {
                refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::TerminalWithoutObjectType {
                        name: terminal.name.clone(),
                        span: terminal.span,
                    }),
                });
                continue;
            }
            let declarations = state_clause::ClauseDeclarations {
                unit: None,
                scope: &scope,
                signatures: &signatures,
                dispatch_tables: &dispatch_tables,
                models: &models,
                checking_limits: limits,
                location: &location,
                nodes_used,
                cancel: Some(cancel),
                staged: None,
                preconditions: &[],
            };
            let mut contract_cx = crate::family::CheckContext::new(
                &declarations,
                contract_limits,
                &mut contract_meter,
                &mut contract_diagnostics,
                &mut contract_scopes,
            )
            .with_source_owner(self_source_owners.get(&terminal.name).cloned());
            match terminal::check_terminal(index, terminal, &declarations, &mut contract_cx) {
                Ok((declaration, used)) => {
                    nodes_used = used;
                    terminals.push(CheckedTerminal {
                        model: terminal.model.clone(),
                        package: terminal.package.clone(),
                        name: Some(terminal.name.clone()),
                        declaration,
                        occurrence: None,
                    });
                }
                Err(refusal) => {
                    let exhausted =
                        matches!(refusal.cause.unwrapped(), CheckCause::ResourceExhausted(_));
                    refusals.push(refusal);
                    if exhausted || cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        // FR-480-AC-22: a record per package under an alias, since two units
        // may bind one alias to two packages.
        for (alias, kind) in &self_alias_names {
            if *kind != AliasKind::Model {
                continue;
            }
            let mut packages: Vec<&String> = models
                .iter()
                .filter(|model| model.alias() == Some(alias.as_str()))
                .map(|model| &model.selection().identity)
                .collect();
            packages.sort();
            packages.dedup();
            if packages.is_empty() && !terminals.iter().any(|terminal| terminal.model == *alias) {
                refusals.push(SemanticCheckRefusal {
                    location: Location::root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::MissingAdmittedModel(alias.clone()),
                    ))),
                });
                return Err(refusals);
            }
            for package in packages {
                if terminals
                    .iter()
                    .any(|terminal| terminal.model == *alias && terminal.package == *package)
                {
                    continue;
                }
                terminals.push(CheckedTerminal {
                    model: alias.clone(),
                    package: package.clone(),
                    name: None,
                    declaration: TerminalDeclaration::None,
                    occurrence: None,
                });
            }
        }
        terminals.sort_by(|left, right| {
            (&left.model, &left.package).cmp(&(&right.model, &right.package))
        });
        // FR-230: each timed model's guard parts, time invariants and
        // `urgent when` predicates, each typed as a Boolean over the state.
        let mut timed_models = {
            let location = Location::root(Origin::Expression);
            let declarations = state_clause::ClauseDeclarations {
                unit: None,
                scope: &scope,
                signatures: &signatures,
                dispatch_tables: &dispatch_tables,
                models: &models,
                checking_limits: limits,
                location: &location,
                nodes_used,
                cancel: Some(cancel),
                staged: None,
                preconditions: &[],
            };
            let mut contract_cx = crate::family::CheckContext::new(
                &declarations,
                contract_limits,
                &mut contract_meter,
                &mut contract_diagnostics,
                &mut contract_scopes,
            );
            let checking = timed_model::Checking {
                declarations: &declarations,
                state_clauses: &state_clause_forms,
                complete_value: crate::value::layer::HeaderLayer::closure(&header_layers)
                    .contains(&crate::value::layer::HeaderLayer::ValueComplete),
                presence_places: &[],
            };
            match timed_model::check(timed_drafts, &checking, &mut contract_cx) {
                Ok((checked, used)) => {
                    nodes_used = used;
                    checked
                }
                Err(refusal) => {
                    let exhausted =
                        matches!(refusal.cause.unwrapped(), CheckCause::ResourceExhausted(_));
                    refusals.push(refusal);
                    if exhausted || cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                    Vec::new()
                }
            }
        };
        // FR-230: each `urgent when` predicate S3 lowers is located at its own
        // site, so its nodes' occurrences resolve.
        for model in &mut timed_models {
            for (_, _, predicate) in model.urgency_predicates() {
                for (site, spans) in &predicate.sites {
                    site_spans.insert(site.clone(), spans.clone());
                }
            }
            // FR-230, FSpec FR-322 "Clause nodes": so is each guard part's
            // and time invariant's predicate.
            for (site, spans) in model.predicate_sites() {
                site_spans.insert(site.clone(), spans.clone());
            }
        }
        // FR-135 to FR-137: each `refinement` declaration, its rows typed as
        // state-clause bodies over the concrete object. FR-147: the
        // `refinement_internals` value is parsed once. A refinement over a
        // concrete protocol is checked in full except for the rows the
        // protocol clause decides, which wait for the clause (FR-136 "Order
        // of the checks"); one whose abstract side is a protocol subject
        // waits for the checked protocol clauses as a whole; its refusals do
        // not stop the unit before the clauses are checked.
        let declared_refinements: std::collections::BTreeSet<&str> = self_refinements
            .iter()
            .map(|refinement| refinement.form.name.name.as_str())
            .collect();
        let internal_lists = refinement::ParsedLists::parse(
            self_refinement_internals.as_ref(),
            &declared_refinements,
        );
        // The defects of the `refinement_internals` value are reported
        // whatever the support set says and whatever else the stage refuses.
        for (owner, defect) in &internal_lists.defects {
            refusals.push(SemanticCheckRefusal {
                location: Location::root(Origin::Expression),
                cause: Box::new(CheckCause::Refinement(Edge::new(RefinementRefusal {
                    refinement: owner.clone().unwrap_or_default(),
                    span: fsl_foundation::Span { start: 0, end: 0 },
                    cause: RefinementCause::InternalList(defect.clone()),
                }))),
            });
        }
        let mut refinement_slots: Vec<Option<CheckedRefinement>> = std::iter::repeat_with(|| None)
            .take(self_refinements.len())
            .collect();
        let mut protocol_refinements = Vec::new();
        // One refinement checked over the protocol clauses given: none
        // before the clauses are checked.
        macro_rules! check_one_refinement {
            ($index:expr, $refinement:expr, $views:expr, $defer_abstract:expr) => {{
                let location = Location::root(Origin::Expression);
                let declarations = state_clause::ClauseDeclarations {
                    unit: None,
                    scope: &scope,
                    signatures: &signatures,
                    dispatch_tables: &dispatch_tables,
                    models: &models,
                    checking_limits: limits,
                    location: &location,
                    nodes_used,
                    cancel: Some(cancel),
                    staged: None,
                    preconditions: &[],
                };
                let mut contract_cx = crate::family::CheckContext::new(
                    &declarations,
                    contract_limits,
                    &mut contract_meter,
                    &mut contract_diagnostics,
                    &mut contract_scopes,
                )
                .with_source_owner(self_source_owners.get(&$refinement.form.name.name).cloned());
                let env = refinement::RefinementEnv {
                    support: self_refinement_support,
                    lists: &internal_lists,
                    protocols: $views,
                    defer_abstract_protocol_resolution: $defer_abstract,
                    clock_reading: &self_clock_reading,
                };
                let (checked, used) = refinement::check_refinement(
                    $refinement,
                    &self_protocols,
                    &declarations,
                    &mut contract_cx,
                    &env,
                );
                nodes_used = used;
                // A limit or a cancellation stops the unit at a refusal, as
                // every other declaration's does.
                let (found, stop) = match checked {
                    refinement::RefinementCheck::Checked(checked) => {
                        refinement_slots[$index] = Some(*checked);
                        (Vec::new(), false)
                    }
                    refinement::RefinementCheck::Protocol(pending) => {
                        let stop = pending.exhausted() || cancel.tripped().is_some();
                        protocol_refinements.push(($index, *pending));
                        (Vec::new(), stop)
                    }
                    refinement::RefinementCheck::Refused(found) => {
                        let stop = cancel.tripped().is_some()
                            || found.iter().any(|refusal| {
                                matches!(
                                    refusal.cause.unwrapped(),
                                    CheckCause::ResourceExhausted(_)
                                )
                            });
                        (found, stop)
                    }
                };
                refusals.extend(found);
                if stop {
                    refusals.extend(
                        protocol_refinements
                            .into_iter()
                            .flat_map(|(_, pending)| pending.into_refusals()),
                    );
                    return Err(refusals);
                }
            }};
        }
        let is_protocol_subject = |refinement: &RefinementDeclaration| {
            matches!(
                refinement.form.abstract_side,
                fsl_forms::AbstractSideForm::Protocol { .. }
            )
        };
        for (index, refinement) in self_refinements.iter().enumerate() {
            if !is_protocol_subject(refinement) {
                check_one_refinement!(index, refinement, &[], false);
            }
        }
        let deferred: Vec<SemanticCheckRefusal> = protocol_refinements
            .iter()
            .flat_map(|(_, pending)| pending.refusals().iter().cloned())
            .collect();
        // A protocol subject's own refusals are reported with the unit's
        // other refusals, whichever stage stops the unit before its clause is
        // checked (FR-136-AC-8).
        if !refusals.is_empty() {
            // FR-136: even though the unit cannot check protocol clauses,
            // protocol-abstract refinements still check their model-only
            // headers and rows. Their abstract protocol name is unresolved
            // only because clause checking is deferred, so suppress that
            // one refusal until the normal protocol pass can resolve it.
            for (index, refinement) in self_refinements.iter().enumerate() {
                if is_protocol_subject(refinement) {
                    check_one_refinement!(index, refinement, &[], true);
                }
            }
            let prechecked_deferred: Vec<SemanticCheckRefusal> = protocol_refinements
                .iter()
                .flat_map(|(_, pending)| pending.refusals().iter().cloned())
                .collect();
            if continue_state_clause_refusals
                && refusals
                    .iter()
                    .all(|refusal| matches!(refusal.location.origin, Origin::StateClause { .. }))
            {
                unit_refusals.append(&mut refusals);
                // The continuation graph is only used to finish independent
                // protocol checks. Do not carry a refused clause without its
                // typed/lowered counterpart into requirement keying below.
                // The package is refused at the unit boundary, so omitting
                // these clauses from this temporary graph cannot emit them.
                state_clause_forms.clear();
                typed_clauses.clear();
            } else {
                return Err(with_deferred(refusals, &prechecked_deferred));
            }
        }
        // FR-220: the model's views, for the symbolic footprints the access
        // classification of a protocol's `parallel` attempts reads.
        let access_views: Option<Vec<crate::model::normalize::EffectiveView>> = model_inputs
            .as_ref()
            .filter(|_| {
                self_protocols.iter().any(|protocol| {
                    !protocol.parallels.is_empty()
                        || protocol
                            .attempts
                            .iter()
                            .any(|attempt| attempt.ordering.is_some())
                })
            })
            .map(|(selected, _, _)| selected.iter().map(|model| model.view.clone()).collect());
        if let Some((selected, _, mut model_meter)) = model_inputs {
            match model_conformance::check(
                &selected,
                &mut model_meter,
                &models,
                &state_clause_forms,
                &typed_clauses,
                pending_types.as_mut().map(std::cell::RefCell::get_mut),
            ) {
                Ok(()) => {}
                Err(model_conformance::StageDenial::Pending(failure)) => {
                    return Err(with_deferred(
                        vec![SemanticCheckRefusal {
                            location: root(Origin::Expression),
                            cause: Box::new(pending_refusal(failure)),
                        }],
                        &deferred,
                    ));
                }
                Err(model_conformance::StageDenial::MissingModel(identity)) => {
                    return Err(with_deferred(
                        vec![SemanticCheckRefusal {
                            location: root(Origin::Expression),
                            cause: Box::new(CheckCause::InternalFault(Box::new(
                                KeyFault::MissingAdmittedModel(identity),
                            ))),
                        }],
                        &deferred,
                    ));
                }
                Err(model_conformance::StageDenial::Incomplete(incomplete)) => {
                    return Err(with_deferred(
                        vec![SemanticCheckRefusal {
                            location: root(Origin::Expression),
                            cause: Box::new(CheckCause::ModelIncomplete(incomplete)),
                        }],
                        &deferred,
                    ));
                }
                Err(model_conformance::StageDenial::Refused(failures)) => {
                    return Err(with_deferred(
                        failures
                            .into_iter()
                            .map(|failure| SemanticCheckRefusal {
                                location: root(Origin::Expression),
                                cause: Box::new(CheckCause::ModelConformance(Box::new(failure))),
                            })
                            .collect(),
                        &deferred,
                    ));
                }
            }
        }
        // FR-110: the staged type admission completes only after the
        // conformance stage found every model redefinition conforming, and
        // before dispatch linking or sealing.
        if let Some(pending) = pending_types.take().map(std::cell::RefCell::into_inner) {
            if let Err(failure) = pending.complete() {
                return Err(with_deferred(
                    vec![SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(type_admission(failure)),
                    }],
                    &deferred,
                ));
            }
        }
        // FR-113: each protocol declaration's scoped anchors, resolved
        // through its nested control scopes (`check::protocol_clause`), and
        // its binders checked against the package's own aliases and native
        // declarations (`scope`, `signatures`) for the no-shadowing rule.
        // FR-114: each `attempt`'s own `contracts` list, bound
        // against its already-resolved operation (`self_protocol_attempts`)
        // and the unit's own checked state clauses (`state_clause_forms`).
        // Independent of every other declaration kind otherwise: a
        // protocol's own content is checked from its own form alone.
        // Once those pass and the control tree and its causal edges compile
        // (FR-218), `protocol_clause::content` checks the rest -- the `using`
        // aliases, roles, node roles and owners, and binder types -- and
        // refuses `unsupported_construct`/`not-yet-implemented` at any
        // construct no checker reads yet (a `predicate` join).
        // `protocol_requirement::check` binds each `requires temporal` and
        // `protocol_relationship::check` each `relationship` (FR-218).
        // `protocol_slots::check` checks every body, guard, `visible` entry,
        // loop proof, `related by` end, replicated role lifetime and the
        // `terminal when` predicate over its readable binders, and
        // `protocol_controls::check` the channels with their FIFO keys,
        // messages, joins and `terminal`/`scheduling` members (FR-218). A
        // protocol compiles only when every part is checked.
        let mut checked_protocols = Vec::with_capacity(self_protocols.len());
        let mut protocol_bindings = Vec::with_capacity(self_protocols.len());
        // The selected protocol profile, which the structural refusals of a
        // protocol's control tree name (FR-218, FR-381).
        let protocol_profile_identity = protocol_profile
            .as_ref()
            .map(|definition| definition.identity.clone());
        // FR-218 "Requirements": the unit's declarations a `requires
        // temporal` name resolves among, each other kind by its keyword.
        let unit_declarations = protocol_requirement::UnitDeclarations::new(
            &self_temporal_clauses,
            &self_protocols,
            state_clause_forms
                .iter()
                .map(|clause| {
                    (
                        clause.name.as_str(),
                        protocol_requirement::UnitDeclarationKind::Other(match clause.kind {
                            filament_semantic_value::temporal::StateClauseKind::Invariant => {
                                "invariant"
                            }
                            filament_semantic_value::temporal::StateClauseKind::Constraint => {
                                "constraint"
                            }
                            filament_semantic_value::temporal::StateClauseKind::Precondition => {
                                "pre"
                            }
                            filament_semantic_value::temporal::StateClauseKind::Postcondition => {
                                "post"
                            }
                        }),
                    )
                })
                .chain(function_kinds.iter().map(|(name, kind)| {
                    (
                        name.as_str(),
                        protocol_requirement::UnitDeclarationKind::Callable(*kind),
                    )
                }))
                .chain(self_terminals.iter().map(|terminal| {
                    (
                        terminal.name.as_str(),
                        protocol_requirement::UnitDeclarationKind::Other("terminal"),
                    )
                }))
                .chain(self_state_graph_claims.iter().map(|claim| {
                    (
                        claim.form.name.name.as_str(),
                        protocol_requirement::UnitDeclarationKind::Other("claim"),
                    )
                }))
                .chain(self_native_names.iter().map(|name| {
                    (
                        name.as_str(),
                        protocol_requirement::UnitDeclarationKind::Other("dimension or unit"),
                    )
                }))
                .chain(scope.type_names().map(|name| {
                    (
                        name,
                        protocol_requirement::UnitDeclarationKind::Other("type"),
                    )
                })),
        );
        // The clauses whose own checks refused something, which a refinement
        // does not resolve against (FR-147 "Abstract side"), and each
        // protocol's place among the checked ones: a refinement over a
        // refused clause reports the clause's refusals alone (FR-136 "Order
        // of the checks").
        let mut refused_protocols: std::collections::BTreeSet<&str> =
            std::collections::BTreeSet::new();
        let mut protocol_places: Vec<Option<usize>> = Vec::with_capacity(self_protocols.len());
        let mut protocol_refused: Vec<bool> = Vec::with_capacity(self_protocols.len());
        // The header's temporal profiles with their aliases, in source order:
        // an `await` reads its clock role under one of them.
        let temporal_aliases: Vec<(&str, TemporalProfile)> = self_profile_selections
            .iter()
            .filter_map(|selection| {
                Some((
                    selection.selection.alias.as_str(),
                    TemporalProfile::from_identity(&selection.selection.identity)?,
                ))
            })
            .collect();
        let mut declared_protocol_names =
            std::collections::BTreeMap::<&str, Vec<fsl_foundation::Span>>::new();
        let mut reported_protocol_names = std::collections::BTreeSet::new();
        for (index, protocol) in self_protocols.iter().enumerate() {
            let refusals_before = refusals.len();
            let name = protocol.name.name.as_str();
            let loci = declared_protocol_names.entry(name).or_default();
            loci.push(protocol.name.span);
            if loci.len() > 1 {
                for &span in loci.iter() {
                    if reported_protocol_names.insert((name, span.start, span.end)) {
                        refusals.push(SemanticCheckRefusal {
                            location: root(Origin::Expression),
                            cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(
                                ProtocolAnchorCause::Ambiguous {
                                    name: protocol.name.name.clone(),
                                    loci: loci.clone(),
                                    span,
                                },
                            ))),
                        });
                    }
                }
            }
            let profile_refusals = protocol_clause::profile_uses(
                protocol,
                &self_alias_names,
                &self_profile_selections,
            );
            let attempts = self_protocol_attempts
                .get(index)
                .map_or(&[][..], Vec::as_slice);
            let anchored = protocol_clause::check(
                protocol,
                &self_alias_names,
                &self_native_names,
                &scope,
                &signatures,
                &unit_declarations,
                attempts,
                &state_clause_forms,
                protocol_clause::Selections {
                    protocol: protocol_profile_identity.as_deref(),
                    temporal: &temporal_aliases,
                    profiles: &self_profile_selections,
                },
            );
            // FR-381: the protocol's activation, captures and compensation
            // templates, through the clause checker over the names each
            // stage may read.
            let obligation_location = root(Origin::Expression);
            let obligation_declarations = state_clause::ClauseDeclarations {
                unit: self_source_owners.get(&protocol.name.name),
                scope: &scope,
                signatures: &signatures,
                dispatch_tables: &dispatch_tables,
                models: &models,
                checking_limits: limits,
                location: &obligation_location,
                nodes_used,
                cancel: Some(cancel),
                staged: None,
                preconditions: &[],
            };
            let mut obligation_cx = crate::family::CheckContext::new(
                &obligation_declarations,
                contract_limits,
                &mut contract_meter,
                &mut contract_diagnostics,
                &mut contract_scopes,
            )
            .with_source_owner(self_source_owners.get(&protocol.name.name).cloned());
            let obligations = protocol_obligation::check(
                protocol,
                anchored.as_ref().ok().map(|(checked, _)| checked),
                protocol_profile_identity.as_deref(),
                &obligation_declarations,
                &mut obligation_cx,
            );
            match anchored {
                Ok((mut checked, bound)) => {
                    refusals.extend(profile_refusals.into_iter().map(|(_, refusal)| refusal));
                    let content =
                        protocol_clause::content(protocol, &self_alias_names, &scope, &models);
                    let content_refused = !content.is_empty();
                    refusals.extend(content);
                    match protocol_requirement::check(
                        index,
                        &self_protocols,
                        &self_temporal_clauses,
                        &unit_declarations,
                    ) {
                        Ok(requirements) => checked.requirements = requirements,
                        Err(requirement_refusals) => refusals.extend(requirement_refusals),
                    }
                    match protocol_memory::check_models(protocol, &checked.controls) {
                        Ok(memory) => checked.memory = memory,
                        Err(memory_refusals) => {
                            refusals.extend(memory_refusals.into_iter().map(|(_, refusal)| refusal))
                        }
                    }
                    match protocol_relationship::check(protocol, &models, &scope) {
                        Ok(relationships) => checked.relationships = relationships,
                        Err(relationship_refusals) => refusals.extend(
                            relationship_refusals
                                .into_iter()
                                .map(|(_, refusal)| refusal),
                        ),
                    }
                    match obligations {
                        protocol_obligation::Obligations::Checked(checked_obligations, used) => {
                            checked.obligations = *checked_obligations;
                            for (template, form) in checked
                                .obligations
                                .compensations
                                .iter_mut()
                                .zip(&protocol.compensations)
                            {
                                template.temporal_profile = temporal_aliases
                                    .iter()
                                    .find(|(alias, _)| *alias == form.using.alias)
                                    .map(|(_, profile)| *profile);
                            }
                            nodes_used = used;
                        }
                        protocol_obligation::Obligations::Refused(obligation_refusals) => {
                            refusals.extend(obligation_refusals);
                        }
                        // `content` refuses a declared type that does not
                        // resolve; with none refused the protocol would be
                        // compiled without its obligations.
                        protocol_obligation::Obligations::Unresolved if !content_refused => {
                            refusals.push(protocol_obligation::unresolved_fault());
                        }
                        protocol_obligation::Obligations::Unresolved => {}
                    }
                    // FR-218: every slot of the `run` tree and `finish`,
                    // over the binders readable at it, after the
                    // obligations' node total.
                    let slot_declarations = state_clause::ClauseDeclarations {
                        nodes_used,
                        ..obligation_declarations
                    };
                    let mut slot_cx = crate::family::CheckContext::new(
                        &slot_declarations,
                        contract_limits,
                        &mut contract_meter,
                        &mut contract_diagnostics,
                        &mut contract_scopes,
                    )
                    .with_source_owner(self_source_owners.get(&protocol.name.name).cloned());
                    match protocol_slots::check(
                        protocol,
                        &checked,
                        &bound,
                        &slot_declarations,
                        &mut slot_cx,
                        &regions,
                        protocol_profile_identity.as_deref(),
                    ) {
                        protocol_slots::Slots::Checked(slots, used) => {
                            checked.slots = *slots;
                            nodes_used = used;
                        }
                        protocol_slots::Slots::Refused(slot_refusals) => {
                            refusals.extend(slot_refusals);
                        }
                        // `content` refuses a binder type that does not
                        // resolve and an owner that is no role; with none
                        // refused the protocol would be compiled without
                        // its slots.
                        protocol_slots::Slots::Unresolved if !content_refused => {
                            refusals.push(protocol_obligation::unresolved_fault());
                        }
                        protocol_slots::Slots::Unresolved => {}
                    }
                    // FR-218: the protocol's channels, joins and
                    // `terminal`/`scheduling` members.
                    let control_declarations = state_clause::ClauseDeclarations {
                        nodes_used,
                        ..obligation_declarations
                    };
                    let mut control_cx = crate::family::CheckContext::new(
                        &control_declarations,
                        contract_limits,
                        &mut contract_meter,
                        &mut contract_diagnostics,
                        &mut contract_scopes,
                    )
                    .with_source_owner(self_source_owners.get(&protocol.name.name).cloned());
                    match protocol_controls::check(
                        protocol,
                        &self_alias_names,
                        &checked.relationships,
                        &checked.roles,
                        &models,
                        &control_declarations,
                        &mut control_cx,
                    ) {
                        Ok((channels, used)) => {
                            checked.channels = channels;
                            checked.owners = protocol_clause::owners(protocol, &checked);
                            nodes_used = used;
                        }
                        Err(control_refusals) => refusals.extend(control_refusals),
                    }
                    let protocol_refused = refusals.len() > refusals_before;
                    if protocol_refused {
                        refused_protocols.insert(protocol.name.name.as_str());
                        protocol_check_refusals.push(ProtocolCheckRefusal {
                            declaration: protocol.name.name.clone(),
                            source_index: index,
                            declaration_span: protocol.name.span,
                            refusals: refusals.split_off(refusals_before),
                        });
                        protocol_places.push(None);
                    } else {
                        protocol_bindings.push(bound);
                        protocol_places.push(Some(checked_protocols.len()));
                        checked_protocols.push(checked);
                    }
                }
                Err(protocol_refusals) => {
                    protocol_places.push(None);
                    let mut owned_refusals: Vec<SemanticCheckRefusal> = profile_refusals
                        .into_iter()
                        .map(|(_, refusal)| refusal)
                        .collect();
                    owned_refusals.extend(protocol_refusals);
                    if let protocol_obligation::Obligations::Refused(obligation_refusals) =
                        obligations
                    {
                        owned_refusals.extend(obligation_refusals);
                    }
                    protocol_check_refusals.push(ProtocolCheckRefusal {
                        declaration: protocol.name.name.clone(),
                        source_index: index,
                        declaration_span: protocol.name.span,
                        refusals: owned_refusals,
                    });
                }
            }
            protocol_refused.push(protocol_places.last().is_some_and(Option::is_none));
            if cancel.tripped().is_some() {
                let mut cancelled = refusals;
                cancelled.extend(
                    protocol_check_refusals
                        .iter()
                        .flat_map(|result| result.refusals.iter().cloned()),
                );
                return Err(with_deferred(cancelled, &deferred));
            }
        }
        // A predicate join naming a protocol that was refused above is a
        // consequence of that refusal, not an ill-typed join target. Keep
        // both the missing-name reference locus and the target's original
        // typed refusal pair in the structured cause.
        let refused_protocol_causes: BTreeMap<String, _> = protocol_check_refusals
            .iter()
            .filter_map(|result| {
                let refusal = result.refusals.first()?;
                Some((
                    result.declaration.clone(),
                    (refusal.cause.code(), refusal.cause.cause()?),
                ))
            })
            .collect();
        for result in protocol_check_refusals.iter_mut() {
            for refusal in &mut result.refusals {
                let CheckCause::ProtocolAnchor(cause) = refusal.cause.as_ref() else {
                    continue;
                };
                let ProtocolAnchorCause::JoinFunctionKind { function, span, .. } = cause.as_ref()
                else {
                    continue;
                };
                let Some((code, dependency_cause)) =
                    refused_protocol_causes.get(function.as_str()).copied()
                else {
                    continue;
                };
                *refusal.cause =
                    CheckCause::ProtocolAnchor(Edge::new(ProtocolAnchorCause::RefusedDependency {
                        function: function.clone(),
                        refused_dependency: Box::new(RefusedProtocolDependency {
                            declaration: function.clone(),
                            code,
                            cause: dependency_cause,
                        }),
                        consequence: true,
                        span: *span,
                    }));
            }
        }
        let original_protocol_index = |checked_index: usize| {
            protocol_places
                .iter()
                .position(|place| *place == Some(checked_index))
                .unwrap_or(checked_index)
        };
        // FR-147: the refinements whose abstract side is a protocol subject,
        // now that every protocol clause of the unit is checked (FR-136
        // "Order of the checks"). A clause refused by its own checks
        // reported its refusals; the refinement that names it reports none
        // for it and gives no `CheckedRefinement`.
        {
            let protocol_views: Vec<refinement::ProtocolView<'_>> = self_protocols
                .iter()
                .map(|form| {
                    let place = checked_protocols
                        .iter()
                        .position(|checked| checked.name == form.name.name.as_str());
                    refinement::ProtocolView {
                        form,
                        checked: place
                            .and_then(|place| checked_protocols.get(place))
                            .filter(|_| !refused_protocols.contains(form.name.name.as_str())),
                        attempts: place
                            .and_then(|place| protocol_bindings.get(place))
                            .map_or(&[], Vec::as_slice),
                    }
                })
                .collect();
            for (index, refinement) in self_refinements.iter().enumerate() {
                if is_protocol_subject(refinement) {
                    check_one_refinement!(index, refinement, &protocol_views, false);
                }
            }
        }
        // FR-136 "Order of the checks": a refinement over a concrete protocol
        // has its rows resolved and its step classes covered now that the
        // clause is checked. A refused clause reports its own refusals
        // alone, and the refinement none beyond those it already found.
        let mut selected_protocols: Vec<Option<refinement::SelectedProtocol>> =
            std::iter::repeat_with(|| None)
                .take(refinement_slots.len())
                .collect();
        let protocol_views: Vec<refinement::ProtocolView<'_>> = self_protocols
            .iter()
            .map(|form| {
                let place = checked_protocols
                    .iter()
                    .position(|checked| checked.name == form.name.name.as_str());
                refinement::ProtocolView {
                    form,
                    checked: place
                        .and_then(|place| checked_protocols.get(place))
                        .filter(|_| !refused_protocols.contains(form.name.name.as_str())),
                    attempts: place
                        .and_then(|place| protocol_bindings.get(place))
                        .map_or(&[], Vec::as_slice),
                }
            })
            .collect();
        for (slot, pending) in protocol_refinements {
            let index = pending.protocol();
            let place = protocol_places.get(index).copied().flatten();
            let clause = match (place, protocol_refused.get(index)) {
                (Some(place), Some(false)) => {
                    match (
                        self_protocols.get(index),
                        checked_protocols.get(place),
                        protocol_bindings.get(place),
                    ) {
                        (Some(form), Some(checked), Some(attempts)) => {
                            Some(refinement::ProtocolClause {
                                form,
                                checked,
                                attempts,
                            })
                        }
                        _ => None,
                    }
                }
                _ => None,
            };
            let location = Location::root(Origin::Expression);
            let declarations = state_clause::ClauseDeclarations {
                unit: None,
                scope: &scope,
                signatures: &signatures,
                dispatch_tables: &dispatch_tables,
                models: &models,
                checking_limits: limits,
                location: &location,
                nodes_used,
                cancel: Some(cancel),
                staged: None,
                preconditions: &[],
            };
            let mut contract_cx = crate::family::CheckContext::new(
                &declarations,
                contract_limits,
                &mut contract_meter,
                &mut contract_diagnostics,
                &mut contract_scopes,
            );
            let (completed, used) = pending.complete(
                clause.as_ref(),
                &protocol_views,
                &declarations,
                &mut contract_cx,
            );
            nodes_used = used;
            match completed {
                Ok((checked, selected)) => {
                    refinement_slots[slot] = Some(checked);
                    selected_protocols[slot] = Some(selected);
                }
                Err(found) => refusals.extend(found),
            }
        }
        // FR-375: a model-abstract refinement whose rows select no protocol
        // was checked before any clause; its catalog takes the clauses over
        // its concrete model now.
        {
            let location = Location::root(Origin::Expression);
            let declarations = state_clause::ClauseDeclarations {
                unit: None,
                scope: &scope,
                signatures: &signatures,
                dispatch_tables: &dispatch_tables,
                models: &models,
                checking_limits: limits,
                location: &location,
                nodes_used,
                cancel: Some(cancel),
                staged: None,
                preconditions: &[],
            };
            for (checked, selected) in refinement_slots.iter_mut().zip(&selected_protocols) {
                let Some(checked) = checked.as_mut().filter(|_| selected.is_none()) else {
                    continue;
                };
                if let Err(fault) =
                    checked.catalog_concrete_protocols(&declarations, &protocol_views)
                {
                    refusals.push(SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                            fault,
                        )))),
                    });
                }
            }
        }
        let (mut refinements, selected_protocols): (Vec<_>, Vec<_>) = refinement_slots
            .into_iter()
            .zip(selected_protocols)
            .filter_map(|(checked, selected)| Some((checked?, selected)))
            .unzip();
        let root_of = |selection: &DomainPackageRef| {
            model_selections
                .iter()
                .position(|held| held.identity == selection.identity)
                .and_then(|index| model_roots.get(index).cloned())
        };
        for checked in &mut refinements {
            checked.package_name = Some(package_name.clone());
            checked.abstract_model_version = model_versions
                .get(&checked.abstract_model_selection().identity)
                .cloned();
            checked.concrete_model_version = model_versions
                .get(&checked.concrete_model_selection().identity)
                .cloned();
            // FSpec FR-375: the refinement's subjects are the selected model
            // packages' `model_root` nodes, of the packages its own unit
            // selects (FR-480 "Selections and imports").
            checked.abstract_subject_node = root_of(checked.abstract_model_selection());
            checked.concrete_subject_node = root_of(checked.concrete_model_selection());
        }
        if !independent_protocols && !protocol_check_refusals.is_empty() {
            return Err(refusals);
        }
        // FR-326: each `temporal` clause, checked through the `TemporalTrace`
        // family's contract under the unit's one temporal profile, then
        // FR-337: its `holds` conditions and `on each` guard typed over its
        // `over` parameter, now that every function signature is known.
        let time_units = time_units::TimeUnits::new(
            &self_units,
            &self_nominal_spans,
            &models,
            &self_dimension_equivalences,
            &source,
            &package_name,
        );
        let step_targets = step_read::StepReadTargets::of(
            &package_name,
            &checked_protocols,
            |name| scope.protocol_named(name),
        );
        let temporal_declarations = temporal_clause::TemporalDeclarations {
            scope: &scope,
            selections: &self_temporal_selections,
            source: &source,
            package_name: &package_name,
            embedding: embedding.as_deref(),
            position_limit: limits.nodes(),
            models: &models,
            protocols: &checked_protocols,
            timed: temporal_clause::TimedContext {
                units: &time_units,
                time_sources: &self_time_sources,
                rational_bits: limits.rational_bits(),
                clock_units: &self_clock_units,
            },
        };
        let mut checked_temporal = Vec::with_capacity(self_temporal_clauses.len());
        for (index, clause) in self_temporal_clauses.iter().enumerate() {
            let mut contract_cx = crate::family::CheckContext::new(
                &temporal_declarations,
                contract_limits,
                &mut contract_meter,
                &mut contract_diagnostics,
                &mut contract_scopes,
            )
            .with_source_owner(self_source_owners.get(&clause.form.name.name).cloned());
            let outcome = temporal_clause::TemporalTraceFamily::check(clause, &mut contract_cx);
            // FR-337: the activation precedes the body in source, so a defect
            // of an `on each` guard refuses ahead of a refusal of the body.
            let body_refused = match &outcome {
                Err(StageFailure::Refused(refusal)) => {
                    temporal_clause::refuses_after_activation(&clause.form, refusal)
                }
                Err(StageFailure::RefusedWithPayload(refusal, _)) => {
                    temporal_clause::refuses_after_activation(&clause.form, refusal)
                }
                Ok(_) | Err(_) => false,
            };
            if body_refused {
                let location = lowering::temporal_location(index, lowering::TemporalSite::Claim);
                let condition_declarations = state_clause::ClauseDeclarations {
                    unit: self_source_owners.get(&clause.form.name.name),
                    scope: &scope,
                    signatures: &signatures,
                    dispatch_tables: &dispatch_tables,
                    models: &models,
                    checking_limits: limits,
                    location: &location,
                    nodes_used,
                    cancel: Some(cancel),
                    staged: None,
                    preconditions: &[],
                };
                let mut condition_cx = crate::family::CheckContext::new(
                    &condition_declarations,
                    contract_limits,
                    &mut contract_meter,
                    &mut contract_diagnostics,
                    &mut contract_scopes,
                );
                if let Some(refusal) = temporal_clause::condition::guard_refusal(
                    index,
                    &clause.form,
                    &condition_declarations,
                    &step_targets,
                    &mut condition_cx.reborrow(&scope),
                ) {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                    continue;
                }
            }
            match outcome {
                Ok(staged) => {
                    let checked = staged.into_value();
                    let location =
                        lowering::temporal_location(index, lowering::TemporalSite::Claim);
                    let condition_declarations = state_clause::ClauseDeclarations {
                        unit: self_source_owners.get(&clause.form.name.name),
                        scope: &scope,
                        signatures: &signatures,
                        dispatch_tables: &dispatch_tables,
                        models: &models,
                        checking_limits: limits,
                        location: &location,
                        nodes_used,
                        cancel: Some(cancel),
                        staged: None,
                        preconditions: &[],
                    };
                    let mut condition_cx = crate::family::CheckContext::new(
                        &condition_declarations,
                        contract_limits,
                        &mut contract_meter,
                        &mut contract_diagnostics,
                        &mut contract_scopes,
                    );
                    match temporal_clause::condition::check_conditions(
                        index,
                        &clause.form,
                        &checked,
                        &condition_declarations,
                        &step_targets,
                        &mut condition_cx.reborrow(&scope),
                    ) {
                        Ok((conditions, used)) => {
                            nodes_used = used;
                            checked_temporal.push((index, checked, conditions));
                        }
                        Err(failed) => {
                            refusals.extend(failed);
                            if cancel.tripped().is_some() {
                                return Err(refusals);
                            }
                        }
                    }
                }
                Err(StageFailure::Limit(limit)) => {
                    refusals.push(SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(limit_cause(&limit)),
                    });
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
                Err(StageFailure::LimitWithPayload(limit, _)) => {
                    refusals.push(SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(limit_cause(&limit)),
                    });
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
                Err(StageFailure::Cancelled(_)) => return Err(refusals),
                Err(StageFailure::Fault(fault)) => {
                    refusals.push(SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                            fault,
                        )))),
                    });
                    return Err(refusals);
                }
                Err(StageFailure::Refused(refusal)) => refusals.push(refusal),
                Err(StageFailure::RefusedWithPayload(refusal, _)) => refusals.push(*refusal),
            }
        }
        // FR-185: the `random`, `reward` and `workload` declarations,
        // resolved, typed and recorded; FR-186: a `probabilistic` claim,
        // resolved, typed and recorded with its obligation identity.
        let task_set_owners: Vec<_> = (0..self_task_set_forms.len())
            .map(|index| {
                self_source_owners
                    .get(&format!("task_set {index}"))
                    .cloned()
            })
            .collect();
        let declaration_owners: Vec<_> = (0..self_probabilistic.len())
            .map(|index| {
                self_source_owners
                    .get(&format!("probabilistic {index}"))
                    .cloned()
            })
            .collect();
        let probabilistic_input = probabilistic::ProbabilisticInput {
            scope: &scope,
            signatures: &signatures,
            dispatch_tables: &dispatch_tables,
            models: &models,
            clock_reading: &self_clock_reading,
            model_objects: &model_objects,
            object_types: &object_types,
            time_sources: &self_time_sources,
            time_units: &time_units,
            preconditions: &precondition_reads,
            profiles: &self_profile_selections,
            limits,
            declaration_owners: &declaration_owners,
            task_set_owners: &task_set_owners,
            cancel,
        };
        let mut probabilistic_cx = crate::family::CheckContext::new(
            &scope,
            contract_limits,
            &mut contract_meter,
            &mut contract_diagnostics,
            &mut contract_scopes,
        );
        let checked_probabilistic = probabilistic::check(
            &self_probabilistic,
            &probabilistic_input,
            &mut probabilistic_cx,
            &mut nodes_used,
        );
        refusals.extend(checked_probabilistic.refusals);
        let probabilistic_formed_units = checked_probabilistic.formed_units;
        let probabilistic_model = checked_probabilistic.model;
        // FR-354: each declaration form of a selected extension, checked
        // against the typed-node schema entry of its production.
        let parser_context = fsl_forms::cst::ParserContext::new();
        let extension_input = extension::ExtensionInput {
            parser: &parser_context,
            scope: &scope,
            signatures: &signatures,
            held: &self_held_extensions,
            limits,
            cancel,
        };
        let checked_extensions = extension::check_forms(
            &self_extension_forms,
            &extension_input,
            &mut probabilistic_cx,
            &mut nodes_used,
        );
        refusals.extend(checked_extensions.refusals);
        let checked_extension_forms = checked_extensions.forms;
        // FSL FR-249: the `release` and `mode` switch declarations, resolved
        // against the task sets and the operations of the admitted models.
        if task_sets_admitted {
            let mut causes = task_set::check_releases(
                &self_task_set_forms,
                &probabilistic_input,
                &mut checked_task_sets,
            );
            causes.extend(task_set::check_mode_switches(
                &self_task_set_forms,
                &probabilistic_input,
                &mut checked_task_sets,
            ));
            refusals.extend(causes.into_iter().map(|cause| SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::Temporal(Edge::new(cause))),
            }));
        }
        // FR-165: each state-graph claim, checked through the `StateGraph`
        // family's contract once every function signature is known, against
        // the same package-wide node total and contract meter.
        let mut checked_state_graph_claims = Vec::with_capacity(self_state_graph_claims.len());
        // FR-940 "Claim names": a claim name names one declaration of any
        // kind, so the later of two declarations that share a name, one of
        // them a state-graph claim, is refused at its name, naming both; the
        // later is the one that follows in source order.
        let mut named: Vec<(&str, fsl_foundation::Span, Option<usize>)> = Vec::new();
        named.extend(self_temporal_clauses.iter().map(|temporal| {
            (
                temporal.form.name.name.as_str(),
                temporal.form.name.span,
                None,
            )
        }));
        named.extend(
            state_clause_names
                .iter()
                .map(|(name, span)| (name.as_str(), *span, None)),
        );
        named.extend(
            self_probabilistic
                .iter()
                .filter_map(|declaration| match declaration {
                    ProbabilisticDeclaration::Claim(claim) => {
                        Some((claim.name.name.as_str(), claim.name.span, None))
                    }
                    _ => None,
                }),
        );
        named.extend(
            self_state_graph_claims
                .iter()
                .enumerate()
                .map(|(position, claim)| {
                    (
                        claim.form.name.name.as_str(),
                        claim.form.name.span,
                        Some(position),
                    )
                }),
        );
        named.sort_by_key(|(_, span, _)| span.start);
        let mut collided = BTreeSet::new();
        for (index, (name, span, graph)) in named.iter().enumerate() {
            let earlier = named[..index].iter().find(|(earlier, _, earlier_graph)| {
                earlier == name && (graph.is_some() || earlier_graph.is_some())
            });
            if let Some((_, earlier_span, _)) = earlier {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::StateGraph(Edge::new(
                        StateGraphCause::AmbiguousName {
                            name: (*name).to_owned(),
                            earlier: *earlier_span,
                            span: *span,
                        },
                    ))),
                });
                if let Some(position) = graph {
                    collided.insert(*position);
                }
            }
        }
        for (position, claim) in self_state_graph_claims.iter().enumerate() {
            let location = root(Origin::Expression);
            if collided.contains(&position) {
                continue;
            }
            let declarations = state_clause::ClauseDeclarations {
                unit: self_source_owners.get(&claim.form.name.name),
                scope: &scope,
                signatures: &signatures,
                dispatch_tables: &dispatch_tables,
                models: &models,
                checking_limits: limits,
                location: &location,
                nodes_used,
                cancel: Some(cancel),
                staged: pending_types.as_ref(),
                preconditions: &[],
            };
            let mut contract_cx = crate::family::CheckContext::new(
                &declarations,
                contract_limits,
                &mut contract_meter,
                &mut contract_diagnostics,
                &mut contract_scopes,
            )
            .with_source_owner(self_source_owners.get(&claim.form.name.name).cloned());
            match state_graph_claim::StateGraphFamily::check(claim, &mut contract_cx) {
                Ok(staged) => {
                    let checked = staged.into_value();
                    nodes_used = checked.nodes_used;
                    checked_state_graph_claims.push(checked);
                }
                Err(StageFailure::Limit(limit)) => {
                    refusals.push(SemanticCheckRefusal {
                        location,
                        cause: Box::new(limit_cause(&limit)),
                    });
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
                Err(StageFailure::LimitWithPayload(limit, _)) => {
                    refusals.push(SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(limit_cause(&limit)),
                    });
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
                Err(StageFailure::Cancelled(_)) => return Err(refusals),
                Err(StageFailure::Fault(fault)) => {
                    refusals.push(SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                            fault,
                        )))),
                    });
                    return Err(refusals);
                }
                Err(StageFailure::Refused(refusal)) => {
                    let exhausted =
                        matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                    refusals.push(refusal);
                    if exhausted {
                        return Err(refusals);
                    }
                }
                Err(StageFailure::RefusedWithPayload(refusal, _)) => {
                    let exhausted =
                        matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_));
                    refusals.push(*refusal);
                    if exhausted {
                        return Err(refusals);
                    }
                }
            }
        }
        // FR-447: each `hybrid` declaration and each claim over one, checked
        // against the same package-wide node total.
        let hybrid_callees = hybrid::Callees {
            signatures: &signatures,
            bodies: &hybrid_bodies,
        };
        let checked_hybrid = hybrid::check_models(
            &self_hybrids,
            &hybrid_callees,
            limits.nodes(),
            &mut nodes_used,
        );
        let checked_hybrid_claims = hybrid::check_claims(
            &self_hybrid_claims,
            &hybrid::ClaimInputs {
                models: &checked_hybrid.models,
                index: &checked_hybrid.index,
                scope: &scope,
                units: &time_units,
                rational_bits: limits.rational_bits(),
                callees: &hybrid_callees,
                node_limit: limits.nodes(),
            },
            &mut nodes_used,
        );
        let hybrid_exhausted = checked_hybrid
            .refusals
            .iter()
            .chain(&checked_hybrid_claims.refusals)
            .any(|refusal| matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_)));
        refusals.extend(checked_hybrid.refusals);
        refusals.extend(checked_hybrid_claims.refusals);
        if hybrid_exhausted {
            return Err(refusals);
        }
        let checked_hybrid_syntheses = hybrid_synthesis::check_forms(
            &self_synthesis_forms,
            &hybrid_synthesis::SynthesisInputs {
                declarations: &self_hybrids,
                models: &checked_hybrid.models,
                index: &checked_hybrid.index,
                scope: &scope,
                source_owners: &self_source_owners,
                node_limit: limits.nodes(),
            },
            &mut nodes_used,
        )?;
        let checked_hybrid_models = checked_hybrid.models;
        let checked_hybrid_claim_list = checked_hybrid_claims.claims;
        // FR-172: each `hyper` clause and `relation`, checked through the
        // `TemporalTrace` family under the unit's one temporal profile. A
        // clause that checks is refused as not emitted, as a `temporal`
        // clause is.
        let hyper_declarations = hyper_clause::HyperDeclarations {
            temporal: temporal_clause::TemporalDeclarations {
                scope: &scope,
                selections: &self_temporal_selections,
                source: &source,
                package_name: &package_name,
                embedding: embedding.as_deref(),
                position_limit: limits.nodes(),
                models: &models,
                protocols: &checked_protocols,
                timed: temporal_clause::TimedContext {
                    units: &time_units,
                    time_sources: &self_time_sources,
                    rational_bits: limits.rational_bits(),
                    clock_units: &self_clock_units,
                },
            },
            models: &models,
            signatures: &signatures,
            dispatch_tables: &dispatch_tables,
            checking_limits: limits,
            cancel: Some(cancel),
            nodes_used: std::cell::Cell::new(nodes_used),
            behaviours_checked: std::cell::Cell::new(0),
            clause_source: std::cell::RefCell::new(None),
        };
        let mut checked_hyper: Vec<hyper_clause::CheckedHyperClause> = Vec::new();
        let mut checked_finite_hyper: Vec<hyper_clause::CheckedFiniteHyperClause> = Vec::new();
        let mut checked_relations: Vec<hyper_clause::CheckedModelRelation> = Vec::new();
        for clause in &self_hyper_clauses {
            let mut contract_cx = crate::family::CheckContext::new(
                &hyper_declarations,
                contract_limits,
                &mut contract_meter,
                &mut contract_diagnostics,
                &mut contract_scopes,
            )
            .with_source_owner(self_source_owners.get(clause.name()).cloned());
            match hyper_clause::HyperTraceFamily::check(clause, &mut contract_cx) {
                Ok(staged) => match staged.into_value() {
                    // FR-488: a clause over `behaviours` is emitted unless
                    // it is one of the constructs S4 refuses.
                    hyper_clause::CheckedHyper::Behaviours(checked) => {
                        match hyper_clause::emission::unemitted(&checked, &models, &scope) {
                            Some(refusal) => refusals.push(refusal),
                            None => checked_hyper.push(*checked),
                        }
                    }
                    hyper_clause::CheckedHyper::Finite(checked) => {
                        checked_finite_hyper.push(*checked);
                    }
                    hyper_clause::CheckedHyper::Relation(relation) => {
                        checked_relations.push(*relation);
                    }
                },
                Err(StageFailure::Limit(limit)) => {
                    refusals.push(SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(limit_cause(&limit)),
                    });
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
                Err(StageFailure::LimitWithPayload(limit, _)) => {
                    refusals.push(SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(limit_cause(&limit)),
                    });
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
                Err(StageFailure::Cancelled(_)) => return Err(refusals),
                Err(StageFailure::Fault(fault)) => {
                    refusals.push(SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                            fault,
                        )))),
                    });
                    return Err(refusals);
                }
                Err(StageFailure::Refused(refusal)) => refusals.push(refusal),
                Err(StageFailure::RefusedWithPayload(refusal, _)) => refusals.push(*refusal),
            }
        }
        // The nodes the hyper conditions checked count against the package's
        // ceiling beside every other declaration's.
        nodes_used = hyper_declarations.nodes_used.get();
        if !refusals.is_empty() {
            return Err(refusals);
        }
        // Static definedness is checked per declaration now, inside
        // `family::check_declaration_body`, immediately after that same
        // declaration's typing -- `calls` (one entry per admitted function,
        // in the same order as `functions`) is collected there, not by a
        // separate pass over `&functions` here. Termination is unchanged: it
        // is still a whole-package call-graph analysis over every
        // declaration's own `calls` at once (see `check_declaration_body`'s
        // own doc for why it cannot move alongside typing/definedness).
        let members: Vec<termination::TerminationSubject<'_>> = drafts
            .iter()
            .map(|(signature, body, _)| termination::TerminationSubject {
                name: &signature.name,
                parameters: &signature.parameters,
                measure: body.measure.as_ref().map(ir::CheckedBody::root),
                calls: &body.calls,
            })
            .collect();
        let mut refusals = termination::check(&members);
        if !refusals.is_empty() {
            return Err(refusals);
        }
        // FR-092/FR-093: lower every function to FR-322 nodes
        // and key them, each callee before its callers, and record every
        // node's source occurrences (FR-062-AC-2/FR-065-AC-3's
        // occurrence-keyed source map). A function's identity is its
        // function node's key; a call's is its `expression` node's key.
        let locations: Vec<Location> = drafts
            .iter()
            .enumerate()
            .map(|(index, (signature, _, _))| body_location(index, &signature.name))
            .collect();
        // What each function's key hashes besides its own body: the
        // functions it calls and the protocols it refers to.
        let function_edges: Vec<(Vec<usize>, Vec<usize>)> = drafts
            .iter()
            .map(|(_, body, _)| {
                let mut callees = body.body.root().callees();
                let mut protocols = body.body.root().protocol_references();
                if let Some(measure) = &body.measure {
                    callees.extend(measure.root().callees());
                    protocols.extend(measure.root().protocol_references());
                }
                let protocols = protocols
                    .into_iter()
                    .filter_map(|source| protocol_places.get(source).copied().flatten())
                    .collect();
                (callees, protocols)
            })
            .collect();
        let mut occurrences = family::OccurrenceMap::default();
        // FR-094: the package's units and every compound unit typing formed,
        // kept until lowering has keyed each one's type node.
        let mut units = scope.types().units().clone();
        units.append(probabilistic_formed_units);
        for (_, body, _) in &drafts {
            units.append(body.formed_units.clone());
        }
        for clause in &mut typed_clauses {
            units.append(std::mem::take(&mut clause.formed_units));
        }
        for (_, _, conditions) in &mut checked_temporal {
            for condition in conditions.all_mut() {
                units.append(std::mem::take(&mut condition.formed_units));
            }
        }
        for clause in &mut checked_hyper {
            for table in clause.take_formed_units() {
                units.append(table);
            }
        }
        for clause in &mut checked_finite_hyper {
            units.append(clause.take_formed_units());
        }
        for claim in &mut checked_state_graph_claims {
            for table in claim.take_formed_units() {
                units.append(table);
            }
        }
        for protocol in &mut checked_protocols {
            units.append(std::mem::take(&mut protocol.obligations.formed_units));
            units.append(std::mem::take(&mut protocol.slots.formed_units));
        }
        let evaluation_units = match FormedUnits::identify(&units) {
            Ok(formed) => formed,
            Err(identity) => {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::Identity(identity)),
                });
                FormedUnits::default()
            }
        };
        let function_formed: Vec<FormedUnits> = drafts
            .iter()
            .zip(&locations)
            .map(
                |((_, body, _), location)| match FormedUnits::identify(&body.formed_units) {
                    Ok(formed) => formed,
                    Err(identity) => {
                        refusals.push(SemanticCheckRefusal {
                            location: location.clone(),
                            cause: Box::new(CheckCause::Identity(identity)),
                        });
                        FormedUnits::default()
                    }
                },
            )
            .collect();
        let mut lowering = lowering::Lowering::new_with_source_owners(
            &scope,
            &owner,
            &source_owners,
            &models,
            &dispatch_tables,
            units,
            protocol_profile.as_ref(),
            drafts.len(),
            &mut occurrences,
            &mut contract_meter,
            &package_name,
        )
        .with_node_limit(limits.nodes(), nodes_used);
        // Relationship declarations are model graph roots. No existing
        // checked value type names one, so root them before lowering the
        // unit's functions; otherwise the relation family disappears from
        // the package even though the selected model declares it.
        let relationship_locations: BTreeMap<String, Location> = models
            .iter()
            .filter_map(|model| {
                let alias = model.alias()?.to_owned();
                Some((alias.clone(), root(Origin::TypeDeclaration { name: alias })))
            })
            .collect();
        if let Err(refusal) = lowering.relationship_nodes(&relationship_locations) {
            refusals.push(refusal);
        }
        // Native selected-document projection needs object declarations even
        // when only an unused population or another model member names them.
        if let Err(refusal) = lowering.selected_object_nodes(&relationship_locations) {
            refusals.push(refusal);
        }
        if let Err(refusal) = lowering.selected_enum_nodes(&relationship_locations) {
            refusals.push(refusal);
        }
        // FR-092/FR-093: the functions and the protocols are lowered in
        // dependency order, each node's callees and referenced protocols
        // keyed before it.
        for (protocol, place) in self_protocols.iter().zip(&protocol_places) {
            let Some(checked) = place.and_then(|place| checked_protocols.get(place)) else {
                continue;
            };
            register_protocol_sites(protocol, checked, &mut type_spans, &mut site_spans);
        }
        let protocol_inputs =
            protocol_reference::inputs(&self_protocols, &protocol_places, &checked_protocols);
        let protocol_list: &[lowering::ProtocolInput<'_>] = match &protocol_inputs {
            Ok(inputs) => inputs,
            Err(refusal) => {
                refusals.push(refusal.clone());
                &[]
            }
        };
        lowering.begin_protocols(
            self_protocols
                .iter()
                .map(|protocol| protocol.name.name.clone())
                .collect(),
        );
        let temporal_positions: BTreeMap<usize, usize> = checked_temporal
            .iter()
            .enumerate()
            .map(|(dense, (source, _, _))| (*source, dense))
            .collect();
        let mut protocol_edges: Vec<(Vec<usize>, Vec<usize>, Vec<usize>)> = protocol_list
            .iter()
            .map(|protocol| {
                let (functions, source_protocols, required) = protocol.dependencies();
                let protocols = source_protocols
                    .into_iter()
                    .filter_map(|source| protocol_places.get(source).copied().flatten())
                    .collect();
                let required = required
                    .iter()
                    .filter_map(|source| temporal_positions.get(source).copied())
                    .collect();
                (functions, protocols, required)
            })
            .collect();
        // A predicate join is a checked function reference even though the
        // function's public node key is attached after lowering. Include its
        // declaration edge now so protocol/function cycles enter the same
        // SCC before either side is keyed.
        for (protocol_index, protocol) in protocol_list.iter().enumerate() {
            for pending in &protocol.checked.pending_predicate_joins {
                if let Some(function) = signatures.position(&pending.name) {
                    protocol_edges[protocol_index].0.push(function);
                }
            }
            protocol_edges[protocol_index].0.sort_unstable();
            protocol_edges[protocol_index].0.dedup();
        }
        let temporal_edges: Vec<(Vec<usize>, Vec<usize>)> = checked_temporal
            .iter()
            .map(|(_, checked, conditions)| {
                let mut functions = Vec::new();
                let mut protocols = Vec::new();
                for condition in conditions.all() {
                    let root = condition.body.root();
                    functions.extend(root.callees());
                    protocols.extend(
                        root.protocol_references()
                            .into_iter()
                            .filter_map(|source| protocol_places.get(source).copied().flatten()),
                    );
                }
                for (fairness, _) in checked.protocol_fairness() {
                    if let Some(index) = protocol_list
                        .iter()
                        .position(|protocol| protocol.form.name.name == fairness.protocol)
                    {
                        protocols.push(index);
                    }
                }
                functions.sort_unstable();
                functions.dedup();
                protocols.sort_unstable();
                protocols.dedup();
                (functions, protocols)
            })
            .collect();
        let deferred_protocol_fairness: BTreeSet<usize> = checked_temporal
            .iter()
            .enumerate()
            .filter_map(|(dense, (source, checked, conditions))| {
                // FSpec FR-828: a clause that reads a step of a protocol with
                // attempts lowers after the protocol's nodes are settled.
                let reads_attempts = conditions.all().any(|condition| {
                    condition
                        .body
                        .root()
                        .step_read_protocols()
                        .into_iter()
                        .any(|read| {
                            protocol_places
                                .get(read)
                                .copied()
                                .flatten()
                                .and_then(|place| protocol_list.get(place))
                                .is_some_and(|protocol| {
                                    protocol
                                        .checked
                                        .controls
                                        .controls
                                        .iter()
                                        .any(|control| control.step() == ControlStep::Attempt)
                                        || !protocol.checked.obligations.compensations.is_empty()
                                })
                        })
                });
                if reads_attempts {
                    return Some(dense);
                }
                checked
                    .protocol_fairness()
                    .any(|(fairness, _)| {
                        protocol_list
                            .iter()
                            .find(|protocol| protocol.form.name.name == fairness.protocol)
                            .is_some_and(|protocol| {
                                protocol
                                    .checked
                                    .controls
                                    .controls
                                    .iter()
                                    .any(|control| control.step() == ControlStep::Attempt)
                                    || !protocol.checked.obligations.compensations.is_empty()
                                    // QSL-4214: the protocol lists this clause in
                                    // `requires temporal`, so its clause waits for
                                    // the nodes the targets name.
                                    || protocol
                                        .checked
                                        .requirements
                                        .iter()
                                        .any(|requirement| requirement.temporal == *source)
                            })
                    })
                    .then_some(dense)
            })
            .collect();
        lowering.defer_protocols_for_fairness(
            protocol_list
                .iter()
                .filter(|protocol| {
                    protocol.checked.requirements.iter().any(|requirement| {
                        temporal_positions
                            .get(&requirement.temporal)
                            .is_some_and(|dense| deferred_protocol_fairness.contains(dense))
                    })
                })
                .map(|protocol| protocol.source_index)
                .collect(),
        );
        let order = lowering::dependency_order(&function_edges, &protocol_edges, &temporal_edges);
        let mut lower_protocol = |lowering: &mut lowering::Lowering<'_>,
                                  _refusals: &mut Vec<SemanticCheckRefusal>,
                                  index: usize,
                                  cyclic: bool| {
            let Some(protocol) = protocol_list.get(index) else {
                return;
            };
            match lowering.protocol_node_step(protocol.source_index, protocol, cyclic) {
                // The refusal of a protocol with an unwritten construct is
                // this check's emission gate, as the refinement's is.
                Ok(unsupported) => {
                    if !self_emit_unwritten_protocols && !unsupported.is_empty() {
                        protocol_check_refusals.push(ProtocolCheckRefusal {
                            declaration: protocol.form.name.name.clone(),
                            source_index: protocol.source_index,
                            declaration_span: protocol.form.name.span,
                            refusals: unsupported,
                        });
                    }
                }
                Err(refusal) => protocol_check_refusals.push(ProtocolCheckRefusal {
                    declaration: protocol.form.name.name.clone(),
                    source_index: protocol.source_index,
                    declaration_span: protocol.form.name.span,
                    refusals: vec![refusal],
                }),
            }
        };
        let lower_functions = |lowering: &mut lowering::Lowering<'_>,
                               refusals: &mut Vec<SemanticCheckRefusal>,
                               group: &lowering::FunctionGroup,
                               in_cycle: bool| {
            let inputs: Vec<lowering::FunctionInput<'_>> = group
                .members
                .iter()
                .filter_map(|&index| {
                    let (signature, body, kind) = drafts.get(index)?;
                    Some(lowering::FunctionInput {
                        name: &signature.name,
                        kind: *kind,
                        location: &locations[index],
                        parameters: &signature.parameters,
                        parameter_spans: function_parameter_spans
                            .get(index)
                            .and_then(|spans| spans.as_deref()),
                        result: &signature.result,
                        body: body.body.root(),
                        body_slots: &body.slot_names,
                        measure: body.measure.as_ref().map(ir::CheckedBody::root),
                        measure_slots: &body.measure_slot_names,
                        population_targets: population_targets
                            .get(index)
                            .map(Vec::as_slice)
                            .unwrap_or_default(),
                        result_population_target: result_population_targets
                            .get(index)
                            .cloned()
                            .flatten(),
                        clause: model_clauses.get(&index),
                    })
                })
                .collect();
            if in_cycle {
                refusals.extend(lowering.function_group_in_cycle(group, &inputs));
            } else {
                refusals.extend(lowering.function_group(group, &inputs));
            }
        };
        let mut hooked: BTreeSet<usize> = BTreeSet::new();
        let mut lowered_temporal: Vec<Option<lowering::LoweredTemporalClause>> =
            std::iter::repeat_with(|| None)
                .take(checked_temporal.len())
                .collect();
        let lower_temporal =
            |lowering: &mut lowering::Lowering<'_>,
             refusals: &mut Vec<SemanticCheckRefusal>,
             dense: usize,
             lowered_temporal: &mut Vec<Option<lowering::LoweredTemporalClause>>| {
                let Some((index, checked, conditions)) = checked_temporal.get(dense) else {
                    return;
                };
                match lowering.temporal_clause(&lowering::TemporalClauseInput {
                    index: *index,
                    clause: checked,
                    conditions,
                }) {
                    Ok(lowered) => {
                        lowering.record_temporal_key(*index, lowered.key.clone());
                        if let Some(slot) = lowered_temporal.get_mut(dense) {
                            *slot = Some(lowered);
                        }
                    }
                    Err(refusal) => {
                        lowering.record_temporal_refused(*index);
                        refusals.push(refusal);
                    }
                }
            };
        for step in &order {
            match step {
                lowering::LoweringStep::Functions(group) => {
                    lower_functions(&mut lowering, &mut refusals, group, false);
                }
                lowering::LoweringStep::Protocol(index) => {
                    lower_protocol(&mut lowering, &mut refusals, *index, false);
                }
                lowering::LoweringStep::Temporal(index) => {
                    if !deferred_protocol_fairness.contains(index) {
                        lower_temporal(&mut lowering, &mut refusals, *index, &mut lowered_temporal);
                    }
                }
                lowering::LoweringStep::Cycle {
                    protocols,
                    functions,
                    temporals,
                } => {
                    let function_indices: Vec<usize> = functions
                        .iter()
                        .flat_map(|group| group.members.iter().copied())
                        .collect();
                    let source_protocols: Vec<usize> = protocols
                        .iter()
                        .filter_map(|index| protocol_list.get(*index))
                        .map(|protocol| protocol.source_index)
                        .collect();
                    lowering.begin_mixed_cycle(&source_protocols, &function_indices);
                    for index in protocols {
                        lower_protocol(&mut lowering, &mut refusals, *index, true);
                    }
                    for group in functions {
                        lower_functions(&mut lowering, &mut refusals, group, true);
                    }
                    let defer_attempt_clause = protocols.iter().any(|index| {
                        protocol_list.get(*index).is_some_and(|protocol| {
                            protocol
                                .checked
                                .controls
                                .controls
                                .iter()
                                .any(|control| control.step() == ControlStep::Attempt)
                        })
                    });
                    if let Err(refusal) = lowering.settle_mixed_cycle(defer_attempt_clause) {
                        refusals.push(refusal);
                    }
                    for index in temporals {
                        if !deferred_protocol_fairness.contains(index) {
                            lower_temporal(
                                &mut lowering,
                                &mut refusals,
                                *index,
                                &mut lowered_temporal,
                            );
                        }
                    }
                }
            }
        }
        // FR-104 "Requirements" (SR-736 FND-008): mint every named
        // operation's frame occurrence up front, in ascending (declaring,
        // name) order, before any clause is lowered, so its ordinal never
        // depends on which clause names it first. FR-105 (SR-751 round 2):
        // each anchor still carries a real clause location (never
        // `generated_location`), because `frame`/`operation_anchor` name no
        // position of their own -- the operation is declared in the domain
        // package, not the unit.
        let clause_locations: Vec<Location> = state_clause_forms
            .iter()
            .enumerate()
            .map(|(index, form)| clause_location(index, &form.name))
            .collect();
        let clause_name_locations: Vec<Location> = (0..state_clause_forms.len())
            .map(lowering::state_clause_name_location)
            .collect();
        // FR-105 "Outputs": each clause's qualified operation reference, where
        // the frame's `generated` occurrence is placed if the clause is the
        // first to name the operation.
        let reference_locations: Vec<Location> = (0..state_clause_forms.len())
            .map(lowering::state_operation_location)
            .collect();
        // FR-114: every protocol attempt's own real location
        // (never `generated_location`), the same reason a clause's own
        // `AnchorInput::location` must be real (FR-096).
        let attempt_locations: Vec<Vec<Location>> = protocol_bindings
            .iter()
            .enumerate()
            .map(|(protocol_index, bindings)| {
                let source_protocol_index = original_protocol_index(protocol_index);
                (0..bindings.len())
                    .map(|attempt_index| {
                        root(Origin::ProtocolAttempt {
                            protocol: source_protocol_index,
                            attempt: attempt_index,
                        })
                    })
                    .collect()
            })
            .collect();
        let attempt_reference_locations: Vec<Vec<Location>> = protocol_bindings
            .iter()
            .enumerate()
            .map(|(protocol_index, bindings)| {
                let source_protocol_index = original_protocol_index(protocol_index);
                (0..bindings.len())
                    .map(|attempt_index| {
                        lowering::protocol_attempt_operation_location(
                            source_protocol_index,
                            attempt_index,
                        )
                    })
                    .collect()
            })
            .collect();
        // FR-381: each `compensate` template's own location, under which its
        // operation is lowered to the same shared anchor and frame nodes an
        // attempt naming the operation is (index-aligned with each checked
        // protocol's `obligations.compensations`).
        let template_locations: Vec<Vec<Location>> = checked_protocols
            .iter()
            .map(|checked| {
                checked
                    .obligations
                    .compensations
                    .iter()
                    .map(|template| {
                        root(Origin::TypeDeclaration {
                            name: lowering::compensation_origin(&checked.name, &template.name),
                        })
                    })
                    .collect()
            })
            .collect();
        // FR-105-AC-11: a frame occurrence uses the first operation-naming
        // clause or protocol attempt in source order. The declaration span
        // start orders candidates; the reference location itself resolves to
        // the qualified operation name in that declaration.
        // FR-488: each `align skip` operation of a hyper clause, resolved to
        // its declaring type and operation, anchored like a clause's.
        let hyper_skipped: Vec<(
            usize,
            usize,
            filament_exact::EffectiveId,
            crate::model::operation::OperationDeclaration,
            Location,
        )> = checked_hyper
            .iter()
            .enumerate()
            .flat_map(|(clause_index, clause)| {
                clause
                    .align_skip()
                    .iter()
                    .enumerate()
                    .filter_map({
                        let models = &models;
                        let scope = &scope;
                        move |(skip_index, key)| {
                            let declaring = models
                                .iter()
                                .find_map(|model| model.effective_id(&key.declaring))?;
                            let operation = scope
                                .operation_declaration(declaring.clone(), key.operation.as_str())?
                                .clone();
                            Some((
                                clause_index,
                                clause.span().start,
                                declaring,
                                operation,
                                hyper_clause::lowering::hyper_location(
                                    clause_index,
                                    hyper_clause::lowering::Site::AlignSkip(skip_index),
                                ),
                            ))
                        }
                    })
                    .collect::<Vec<_>>()
            })
            .collect();
        let relation_operations: Vec<
            Vec<(
                filament_exact::EffectiveId,
                crate::model::operation::OperationDeclaration,
                Location,
            )>,
        > = checked_relations
            .iter()
            .enumerate()
            .map(|(relation_index, relation)| {
                relation
                    .executions()
                    .iter()
                    .zip(relation.execution_aliases())
                    .enumerate()
                    .filter_map(|(execution_index, ((_, operation), alias))| {
                        let model =
                            scope.declared_model(&models, relation.name(), alias.as_str())?;
                        let declaring = model.effective_id(&operation.declaring)?;
                        let declaration = scope
                            .operation_declaration(declaring.clone(), operation.operation.as_str())?
                            .clone();
                        Some((
                            declaring,
                            declaration,
                            hyper_clause::lowering::hyper_location(
                                relation_index,
                                hyper_clause::lowering::Site::RelationExecution(
                                    relation_index,
                                    execution_index,
                                ),
                            ),
                        ))
                    })
                    .collect()
            })
            .collect();
        let mut source_ordered_anchors: Vec<(usize, lowering::AnchorInput<'_>)> =
            state_clause_forms
                .iter()
                .zip(clause_locations.iter().zip(&reference_locations))
                .filter_map(|(form, (location, reference))| {
                    form.operation.as_ref().map(|operation| {
                        (
                            form.spans.declaration.start,
                            lowering::AnchorInput {
                                declaring: operation.declaring.clone(),
                                operation: &operation.declaration,
                                location,
                                reference,
                            },
                        )
                    })
                })
                .collect();
        for (protocol_index, ((bindings, locations), references)) in protocol_bindings
            .iter()
            .zip(&attempt_locations)
            .zip(&attempt_reference_locations)
            .enumerate()
        {
            let source_protocol_index = original_protocol_index(protocol_index);
            for ((bound, location), reference) in bindings.iter().zip(locations).zip(references) {
                let source_order = self_protocols
                    .get(source_protocol_index)
                    .and_then(|protocol| protocol.declarations.get(bound.declaration))
                    .map_or(usize::MAX, |declaration| declaration.name.span.start);
                source_ordered_anchors.push((
                    source_order,
                    lowering::AnchorInput {
                        declaring: bound.operation.declaring.clone(),
                        operation: &bound.operation.declaration,
                        location,
                        reference,
                    },
                ));
            }
        }
        for (_, source_order, declaring, operation, location) in &hyper_skipped {
            source_ordered_anchors.push((
                *source_order,
                lowering::AnchorInput {
                    declaring: declaring.clone(),
                    operation,
                    location,
                    reference: location,
                },
            ));
        }
        for (relation_index, executions) in relation_operations.iter().enumerate() {
            for (declaring, operation, location) in executions {
                source_ordered_anchors.push((
                    checked_relations[relation_index].span().start,
                    lowering::AnchorInput {
                        declaring: declaring.clone(),
                        operation,
                        location,
                        reference: location,
                    },
                ));
            }
        }
        source_ordered_anchors.sort_by_key(|(source_order, _)| *source_order);
        let mut anchors: Vec<lowering::AnchorInput<'_>> = source_ordered_anchors
            .into_iter()
            .map(|(_, anchor)| anchor)
            .collect();
        for (checked, locations) in checked_protocols.iter().zip(&template_locations) {
            for (template, location) in checked.obligations.compensations.iter().zip(locations) {
                anchors.push(lowering::AnchorInput {
                    declaring: template.operation.declaring.clone(),
                    operation: &template.operation.declaration,
                    location,
                    reference: location,
                });
            }
        }
        // FR-230-AC-35: resolve each admitted tick operation to the same
        // declaration and operation-anchor machinery used by clauses and
        // protocol attempts. Keep the input owned here so the anchor joins
        // the canonical frame-registration order above.
        let timed_operations: Vec<(
            usize,
            filament_exact::EffectiveId,
            crate::model::operation::OperationDeclaration,
            Location,
            Location,
        )> = self_time_sources
            .iter()
            .enumerate()
            .filter_map(|(index, source)| {
                let TimeSourceKind::Tick { .. } = source.source else {
                    return None;
                };
                let key = source.tick_operation_key.as_ref()?;
                let model = models.iter().find(|model| source.times(model))?;
                let (declaring, name) = model.operation_anchor_declaration(key)?;
                let operation = scope
                    .operation_declaration(declaring.clone(), &name)?
                    .clone();
                Some((
                    index,
                    declaring,
                    operation,
                    root(Origin::TypeDeclaration {
                        name: time_source_origin(index),
                    }),
                    root(Origin::TypeDeclaration {
                        name: time_operation_origin(index),
                    }),
                ))
            })
            .collect();
        for (_, declaring, operation, location, reference) in &timed_operations {
            anchors.push(lowering::AnchorInput {
                declaring: declaring.clone(),
                operation,
                location,
                reference,
            });
        }
        if let Err(refusal) = lowering.register_frame_occurrences(&anchors) {
            refusals.push(refusal);
        }
        for (index, declaring, operation, location, reference) in &timed_operations {
            let anchor = lowering::AnchorInput {
                declaring: declaring.clone(),
                operation,
                location,
                reference,
            };
            match lowering.time_source_anchor(&anchor) {
                Ok(key) => self_time_sources[*index].tick_operation_anchor = Some(key),
                Err(refusal) => refusals.push(refusal),
            }
        }
        // FSpec FR-322 "Timed-model nodes": the `clock_place` template of
        // each clock of each dense model, located at its time declaration,
        // which a `presence_read` and a clause name, before any clause whose
        // body reads a presence (FSpec FR-322 `CW-05`).
        for model in &mut timed_models {
            let Some((index, source)) = self_time_sources
                .iter()
                .enumerate()
                .find(|(_, source)| model.is_timed_by(source))
            else {
                continue;
            };
            let declaration = root(Origin::TypeDeclaration {
                name: time_source_origin(index),
            });
            match lowering.clock_places(model.clocks(), source.model_node.clone(), &declaration) {
                Ok(places) => model.set_place_nodes(places),
                Err(refusal) => refusals.push(refusal),
            }
        }
        // FR-488: the `operation_anchor` of each `align skip` operation.
        let mut hyper_align: Vec<Vec<filament_exact::NodeKey>> =
            vec![Vec::new(); checked_hyper.len()];
        for (clause_index, _, declaring, operation, location) in &hyper_skipped {
            let anchor = lowering::AnchorInput {
                declaring: declaring.clone(),
                operation,
                location,
                reference: location,
            };
            match lowering.align_skip_anchor(&anchor) {
                Ok(key) => hyper_align[*clause_index].push(key),
                Err(refusal) => refusals.push(refusal),
            }
        }
        // S3 resolves every listed operation, so a clause whose anchors fall
        // short of its list is a broken invariant, never a silent drop.
        for (clause, align) in checked_hyper.iter().zip(&hyper_align) {
            if align.len() != clause.align_skip().len() && refusals.is_empty() {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "S3",
                            "align-skip-operation-resolves",
                        ),
                    )))),
                });
            }
        }
        // FR-104: each state clause after every function it may call,
        // minting its node identity and recording its `claim` occurrence.
        // FR-114: each protocol attempt, bound (S3) to its
        // operation, lowered to that operation's `operation_anchor` and
        // `frame` node identity through the same machinery a `pre`/`post`
        // clause's own binding calls (`Lowering::protocol_attempt`) -- no
        // second frame node concept. Clauses and attempts are lowered in one
        // pass, in source order of their declarations (SR-770 FND-004), so
        // the `anchor` occurrences of an operation named by both get
        // ordinals in source order, as FR-114 "Behavior" requires.
        enum Lowerable {
            Clause(usize),
            Attempt(usize, usize),
            Template(usize, usize),
        }
        let mut lowering_order: Vec<(usize, Lowerable)> = state_clause_forms
            .iter()
            .enumerate()
            .map(|(index, form)| (form.spans.declaration.start, Lowerable::Clause(index)))
            .collect();
        for (protocol_index, bindings) in protocol_bindings.iter().enumerate() {
            let source_protocol_index = original_protocol_index(protocol_index);
            let declarations = self_protocols
                .get(source_protocol_index)
                .map(|protocol| protocol.declarations.as_slice())
                .unwrap_or_default();
            for (attempt_index, bound) in bindings.iter().enumerate() {
                let start = declarations
                    .get(bound.declaration)
                    .map(|declaration| declaration.name.span.start)
                    .unwrap_or_default();
                lowering_order.push((start, Lowerable::Attempt(protocol_index, attempt_index)));
            }
        }
        for (protocol_index, checked) in checked_protocols.iter().enumerate() {
            let source_protocol_index = original_protocol_index(protocol_index);
            let forms = self_protocols
                .get(source_protocol_index)
                .map(|protocol| protocol.compensations.as_slice())
                .unwrap_or_default();
            for template_index in 0..checked.obligations.compensations.len() {
                let start = forms
                    .get(template_index)
                    .map(|form| form.name.span.start)
                    .unwrap_or_default();
                lowering_order.push((start, Lowerable::Template(protocol_index, template_index)));
            }
        }
        lowering_order.sort_by_key(|(start, _)| *start);
        let mut lowered_templates: Vec<Vec<Option<lowering::LoweredAttempt>>> = checked_protocols
            .iter()
            .map(|checked| {
                std::iter::repeat_with(|| None)
                    .take(checked.obligations.compensations.len())
                    .collect()
            })
            .collect();
        let mut lowered_clauses: Vec<Option<lowering::LoweredClause>> =
            std::iter::repeat_with(|| None)
                .take(state_clause_forms.len())
                .collect();
        let mut lowered_attempts: Vec<Vec<Option<lowering::LoweredAttempt>>> = protocol_bindings
            .iter()
            .map(|bindings| {
                std::iter::repeat_with(|| None)
                    .take(bindings.len())
                    .collect()
            })
            .collect();
        for (_, item) in lowering_order {
            match item {
                Lowerable::Clause(index) => {
                    let (Some(form), Some(typed), Some(location), Some(name_location), Some(slot)) = (
                        state_clause_forms.get(index),
                        typed_clauses.get(index),
                        clause_locations.get(index),
                        clause_name_locations.get(index),
                        lowered_clauses.get_mut(index),
                    ) else {
                        continue;
                    };
                    let input = lowering::StateClauseInput {
                        kind: form.kind,
                        location,
                        name_location,
                        context: form.context.clone(),
                        anchor: form
                            .operation
                            .as_ref()
                            .map(|operation| lowering::AnchorInput {
                                declaring: operation.declaring.clone(),
                                operation: &operation.declaration,
                                location,
                                reference: location,
                            }),
                        parameters: &typed.parameters,
                        body: typed.body.root(),
                        body_slots: &typed.slot_names,
                        population_types: &typed.population_types,
                        execution_point: form.execution_point.clone(),
                    };
                    match lowering.state_clause(&input) {
                        Ok(lowered) => *slot = Some(lowered),
                        Err(refusal) => refusals.push(refusal),
                    }
                }
                Lowerable::Attempt(protocol_index, attempt_index) => {
                    let (Some(bound), Some(location), Some(slot)) = (
                        protocol_bindings
                            .get(protocol_index)
                            .and_then(|bindings| bindings.get(attempt_index)),
                        attempt_locations
                            .get(protocol_index)
                            .and_then(|locations| locations.get(attempt_index)),
                        lowered_attempts
                            .get_mut(protocol_index)
                            .and_then(|lowered| lowered.get_mut(attempt_index)),
                    ) else {
                        continue;
                    };
                    let input = lowering::AttemptInput {
                        location,
                        anchor: lowering::AnchorInput {
                            declaring: bound.operation.declaring.clone(),
                            operation: &bound.operation.declaration,
                            location,
                            reference: location,
                        },
                        frame_population: bound.frame_population.clone(),
                    };
                    match lowering.protocol_attempt(&input) {
                        Ok(lowered) => *slot = Some(lowered),
                        Err(refusal) => refusals.push(refusal),
                    }
                }
                Lowerable::Template(protocol_index, template_index) => {
                    let (Some(template), Some(location), Some(slot)) = (
                        checked_protocols.get(protocol_index).and_then(|checked| {
                            checked.obligations.compensations.get(template_index)
                        }),
                        template_locations
                            .get(protocol_index)
                            .and_then(|locations| locations.get(template_index)),
                        lowered_templates
                            .get_mut(protocol_index)
                            .and_then(|lowered| lowered.get_mut(template_index)),
                    ) else {
                        continue;
                    };
                    let input = lowering::AttemptInput {
                        location,
                        anchor: lowering::AnchorInput {
                            declaring: template.operation.declaring.clone(),
                            operation: &template.operation.declaration,
                            location,
                            reference: location,
                        },
                        frame_population: template.frame_population.clone(),
                    };
                    match lowering.protocol_attempt(&input) {
                        Ok(lowered) => *slot = Some(lowered),
                        Err(refusal) => refusals.push(refusal),
                    }
                }
            }
        }
        // FR-180: lower every checked model relation once state-clause nodes
        // and operation anchors are available for its closed FR-477 joins.
        let mut lowered_relations = Vec::with_capacity(checked_relations.len());
        for (index, relation) in checked_relations.iter().enumerate() {
            let Some(operations) = relation_operations.get(index) else {
                continue;
            };
            let anchors: Vec<lowering::AnchorInput<'_>> = operations
                .iter()
                .map(|(declaring, operation, location)| lowering::AnchorInput {
                    declaring: declaring.clone(),
                    operation,
                    location,
                    reference: location,
                })
                .collect();
            let mut subjects = Vec::new();
            let mut seen_aliases = BTreeSet::new();
            for alias in relation.execution_aliases() {
                if !seen_aliases.insert(alias) {
                    continue;
                }
                let Some(model) = scope.declared_model(&models, relation.name(), alias.as_str())
                else {
                    refusals.push(SemanticCheckRefusal {
                        location: hyper_clause::lowering::hyper_location(
                            index,
                            hyper_clause::lowering::Site::Relation(index),
                        ),
                        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "S4",
                                "step-relation-subject-selected",
                            ),
                        )))),
                    });
                    continue;
                };
                match model_root_key(model.selection()) {
                    Ok(key) => subjects.push((alias.clone(), key)),
                    Err(_) => refusals.push(SemanticCheckRefusal {
                        location: hyper_clause::lowering::hyper_location(
                            index,
                            hyper_clause::lowering::Site::Relation(index),
                        ),
                        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "S4",
                                "step-relation-model-root-keyed",
                            ),
                        )))),
                    }),
                }
            }
            match lowering.step_relation(&lowering::StepRelationInput {
                index,
                relation,
                anchors: &anchors,
                subjects: &subjects,
                state_forms: &state_clause_forms,
                state_nodes: &lowered_clauses,
            }) {
                Ok(lowered) => lowered_relations.push(lowered),
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        // FR-105 "Boolean model-field transitions": the derived
        // `state`/`transition` node of each eligible (operation, Boolean
        // field) pair, from the lowered `pre` and `post` clauses.
        if refusals.is_empty() {
            let transition_clauses: Vec<lowering::TransitionClause<'_>> = state_clause_forms
                .iter()
                .zip(&lowered_clauses)
                .zip(&clause_locations)
                .filter_map(|((form, lowered), location)| {
                    let operation = form.operation.as_ref()?;
                    Some(lowering::TransitionClause {
                        kind: form.kind,
                        name: form.name.as_str(),
                        source_order: form.spans.declaration.start,
                        location,
                        context: form.context.clone(),
                        declaring: operation.declaring.clone(),
                        operation: &operation.declaration,
                        has_execution_point: form.execution_point.is_some(),
                        lowered: lowered.as_ref()?,
                    })
                })
                .collect();
            if let Err(refusal) = lowering.state_transitions(&transition_clauses) {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
        // FR-092: the node of each protocol that holds an `attempt`, now that
        // the operation anchors and state clauses its attempts name are keyed.
        let attempt_nodes_written = refusals.is_empty();
        if attempt_nodes_written {
            let attempts: Vec<Vec<lowering::AttemptNodes>> = protocol_bindings
                .iter()
                .zip(&lowered_attempts)
                .map(|(bindings, lowered)| {
                    bindings
                        .iter()
                        .zip(lowered)
                        .filter_map(|(bound, lowered)| {
                            let contracts = bound
                                .contracts
                                .iter()
                                .map(|&index| {
                                    lowered_clauses
                                        .get(index)
                                        .and_then(Option::as_ref)
                                        .map(|clause| clause.key.clone())
                                })
                                .collect::<Option<Vec<_>>>()?;
                            Some(lowering::AttemptNodes {
                                declaration: bound.declaration,
                                anchor: lowered.as_ref()?.binding.anchor.clone(),
                                contracts,
                            })
                        })
                        .collect()
                })
                .collect();
            let compensations: Vec<Vec<lowering::CompensationNodes>> = checked_protocols
                .iter()
                .zip(&lowered_templates)
                .map(|(checked, lowered)| {
                    checked
                        .obligations
                        .compensations
                        .iter()
                        .enumerate()
                        .filter_map(|(declaration, _)| {
                            Some(lowering::CompensationNodes {
                                declaration,
                                anchor: lowered.get(declaration)?.as_ref()?.binding.anchor.clone(),
                            })
                        })
                        .collect()
                })
                .collect();
            match protocol_reference::inputs(&self_protocols, &protocol_places, &checked_protocols)
            {
                Ok(inputs) => {
                    // QSL-4214: lower a temporal clause with protocol fairness
                    // targets when the protocol that requires it is keyed. It
                    // runs only once every protocol the clause targets has
                    // recorded its nodes. Order limit: if P2 requires a clause
                    // that targets P, declared after P2, the hook does not lower
                    // it for P2 (P2 refuses `MissingName`) and the protocols
                    // after P2 are not keyed. A two-pass order would lift it.
                    let mut lower_required =
                        |lowering: &mut lowering::Lowering<'_>, source: usize| {
                            let Some(&dense) = temporal_positions.get(&source) else {
                                return;
                            };
                            let ready = checked_temporal.get(dense).is_some_and(|(_, c, _)| {
                                c.protocol_fairness().all(|(fairness, _)| {
                                    lowering.has_protocol_members(&fairness.protocol)
                                })
                            });
                            if ready
                                && deferred_protocol_fairness.contains(&dense)
                                && hooked.insert(dense)
                            {
                                lower_temporal(
                                    lowering,
                                    &mut refusals,
                                    dense,
                                    &mut lowered_temporal,
                                );
                            }
                        };
                    if let Err(refusal) = lowering.protocol_nodes_with_attempts(
                        &inputs,
                        &attempts,
                        &compensations,
                        &mut lower_required,
                    ) {
                        refusals.push(refusal);
                        if cancel.tripped().is_some() {
                            return Err(refusals);
                        }
                    }
                }
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        for index in deferred_protocol_fairness {
            if hooked.contains(&index) {
                continue;
            }
            lower_temporal(&mut lowering, &mut refusals, index, &mut lowered_temporal);
        }
        // FR-375: a protocol subject's abstract side names the emitted
        // protocol clause node. Resolve it after dependency-ordered protocol
        // lowering (and after attempt-bearing clauses receive their nodes).
        for checked in &mut refinements {
            let AbstractSide::Protocol { clause, dependency } = &checked.abstract_side else {
                continue;
            };
            checked.abstract_protocol = if let Some(dependency) = dependency {
                scope
                    .imported_packages()
                    .find(|import| import.identity == *dependency)
                    .and_then(|import| import.graph.protocol_clause_key(clause))
                    .cloned()
            } else {
                self_protocols
                    .iter()
                    .position(|protocol| protocol.name.name == *clause)
                    .and_then(|index| lowering.protocol_key(index, &root(Origin::Expression)).ok())
            };
            if let Some(dependency) = dependency {
                checked.abstract_external_subject_node = scope
                    .imported_packages()
                    .find(|import| import.identity == *dependency)
                    .and_then(|import| {
                        import
                            .graph
                            .model_roots()
                            .find(|(selection, _)| {
                                selection.identity == checked.abstract_model_selection.identity
                            })
                            .map(|(_, root)| root)
                    });
            }
        }
        // FSpec FR-368: each clause's own node, its subject's derived-item
        // anchor; a clause with no node keeps none.
        for (index, place) in protocol_places.iter().enumerate() {
            if let Some(checked) = place.and_then(|place| checked_protocols.get_mut(place)) {
                checked.node = lowering.protocol_key(index, &root(Origin::Expression)).ok();
            }
        }
        // FR-135: the clause a refinement's rows select, by its node. This
        // follows temporal lowering because a selected protocol may require
        // one of those clause nodes.
        for (checked, selected) in refinements.iter_mut().zip(&selected_protocols) {
            let Some(selected) = selected else {
                continue;
            };
            match lowering.protocol_key(selected.protocol(), &root(Origin::Expression)) {
                Ok(key) => checked.concrete_protocol = Some(key),
                Err(refusal)
                    if self_emit_unwritten_protocols
                        && matches!(
                            refusal.cause.as_ref(),
                            CheckCause::ProtocolReference(cause)
                                if cause.construct().is_some()
                        ) => {}
                Err(refusal)
                    if !attempt_nodes_written
                        && matches!(
                            refusal.cause.as_ref(),
                            CheckCause::ProtocolReference(cause)
                                if cause.construct()
                                    == Some(ProtocolConstruct::ReferenceToAttemptProtocol)
                        ) => {}
                Err(refusal) => {
                    refusals.push(selected.unkeyed(refusal));
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        // FR-488: each emitted hyper clause over `behaviours`, after every
        // function its conditions may call.
        let mut lowered_hyper = Vec::with_capacity(checked_hyper.len());
        for (index, clause) in checked_hyper.iter().enumerate() {
            let align = hyper_align.get(index).map_or(&[][..], Vec::as_slice);
            if align.len() != clause.align_skip().len() {
                continue;
            }
            let mut subject_roots = Vec::with_capacity(clause.aliases().len());
            for alias in clause.aliases() {
                let root = scope
                    .declared_model(&models, clause.name(), alias.as_str())
                    .and_then(|model| model_root_key(model.selection()).ok());
                match root {
                    Some(root) => subject_roots.push(root),
                    None => refusals.push(SemanticCheckRefusal {
                        location: hyper_clause::lowering::hyper_location(
                            index,
                            hyper_clause::lowering::Site::Claim,
                        ),
                        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "S4",
                                "hyper-subject-model-root-keyed",
                            ),
                        )))),
                    }),
                }
            }
            if subject_roots.len() != clause.aliases().len() {
                continue;
            }
            match lowering.hyper_clause(&lowering::HyperClauseInput {
                index,
                clause,
                align_skip: align,
                subject_roots: &subject_roots,
            }) {
                Ok(lowered) => lowered_hyper.push(lowered),
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        let mut lowered_finite_hyper = Vec::with_capacity(checked_finite_hyper.len());
        for (finite_index, clause) in checked_finite_hyper.iter().enumerate() {
            match lowering.finite_hyper_clause(&lowering::FiniteHyperClauseInput {
                index: checked_hyper.len() + finite_index,
                clause,
            }) {
                Ok(lowered) => lowered_finite_hyper.push(lowered),
                Err(refusal) => refusals.push(refusal),
            }
        }
        // FR-410: each checked state-graph claim, after every function its
        // predicates may call.
        let mut lowered_state_graph = Vec::with_capacity(checked_state_graph_claims.len());
        for (index, claim) in checked_state_graph_claims.iter().enumerate() {
            match lowering.state_graph_claim(&lowering::StateGraphClaimInput { index, claim }) {
                Ok(lowered) => lowered_state_graph.push(lowered),
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        let mut lowered_syntheses = Vec::with_capacity(checked_syntheses.len());
        for checked in &checked_syntheses {
            let index = checked.source_index();
            let location = lowering::synthesis_location(index, &checked.form.name.name);
            let Origin::TypeDeclaration { name } = &location.origin else {
                continue;
            };
            type_spans.insert(name.clone(), checked.form.span);
            let satisfies = lowering::synthesis_satisfies_location(index, &checked.form.name.name);
            if let Origin::TypeDeclaration { name } = satisfies.origin {
                site_spans.insert(name, checked.form.satisfies.spans.clone());
            }
            if let Some(objective) = &checked.form.objective {
                let objective_site =
                    lowering::synthesis_objective_location(index, &checked.form.name.name);
                if let Origin::TypeDeclaration { name } = objective_site.origin {
                    site_spans.insert(name, objective.expression.spans.clone());
                }
            }
            match lowering.synthesis_request(index, checked) {
                Ok(key) => lowered_syntheses.push(key),
                Err(refusal) => refusals.push(refusal),
            }
        }
        // FSpec FR-640: the nodes each checked random parameter and
        // workload refers to.
        let lowered_rewards = match lowering.probabilistic_declarations(&probabilistic_model) {
            Ok(keys) => keys,
            Err(refusal) => {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
                Vec::new()
            }
        };
        // FR-498: each checked probabilistic claim's node.
        let lowered_probabilistic =
            match lowering.probabilistic_claims(&probabilistic_model, &lowered_rewards) {
                Ok(keys) => Some(keys),
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                    None
                }
            };
        // FSpec FR-322 "Clock-reading predicate expression": each timed
        // model lists the constraints the claims name on its clocks.
        for claimed in lowering.claim_constraints() {
            if !timed_models
                .iter_mut()
                .any(|model| model.add_claim_constraint(claimed))
            {
                refusals.push(SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "S3",
                            "clock-predicate-constraint-names-a-timed-clock",
                        ),
                    )))),
                });
            }
        }
        // FR-447, FSpec FR-481: each checked hybrid model, then each claim
        // over one, after every function their terms may call.
        let mut lowered_hybrids = Vec::with_capacity(checked_hybrid_models.len());
        for (index, model) in checked_hybrid_models.iter().enumerate() {
            match lowering.hybrid_model(&lowering::HybridModelInput {
                index,
                model,
                signatures: signatures.as_slice(),
            }) {
                Ok(lowered) => lowered_hybrids.push(lowered),
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        let mut lowered_hybrid_claims = Vec::with_capacity(checked_hybrid_claim_list.len());
        if lowered_hybrids.len() == checked_hybrid_models.len() {
            for (index, claim) in checked_hybrid_claim_list.iter().enumerate() {
                let (Some(model), Some(lowered)) = (
                    checked_hybrid_models.get(claim.model.get()),
                    lowered_hybrids.get(claim.model.get()),
                ) else {
                    continue;
                };
                match lowering.hybrid_claim(&lowering::HybridClaimInput {
                    index,
                    claim,
                    model,
                    lowered,
                    signatures: signatures.as_slice(),
                }) {
                    Ok(lowered) => lowered_hybrid_claims.push((index, lowered)),
                    Err(refusal) => {
                        refusals.push(refusal);
                        if cancel.tripped().is_some() {
                            return Err(refusals);
                        }
                    }
                }
            }
        }
        // FR-354, FSpec FR-469: each checked declaration form of a selected
        // extension, after every function its clause values may call.
        // A node-kind clause references its target form's node, so each
        // form is lowered after the forms it names.
        let mut lowered_extensions: Vec<Option<filament_exact::NodeKey>> =
            vec![None; checked_extension_forms.len()];
        let mut pending: Vec<usize> = (0..checked_extension_forms.len()).collect();
        while !pending.is_empty() {
            let before = pending.len();
            pending.retain(|&index| {
                let Some(form) = &checked_extension_forms[index] else {
                    return false;
                };
                let ready = form.clauses.iter().all(|clause| match clause.value {
                    extension::ClauseValue::Form(target) => lowered_extensions[target].is_some(),
                    extension::ClauseValue::Checked(_) => true,
                });
                if !ready || cancel.tripped().is_some() {
                    return true;
                }
                match lowering.extension_form(&lowering::ExtensionFormInput {
                    index,
                    form,
                    lowered: &lowered_extensions,
                }) {
                    Ok(key) => lowered_extensions[index] = Some(key),
                    Err(refusal) => refusals.push(refusal),
                }
                false
            });
            if cancel.tripped().is_some() {
                return Err(refusals);
            }
            if pending.len() == before {
                break;
            }
        }
        // FR-411, FSpec FR-476: each checked `terminal` declaration, after
        // every function its predicate may call.
        let mut lowered_terminals = Vec::with_capacity(terminals.len());
        for (index, declaration) in self_terminals.iter().enumerate() {
            let Some(checked) = terminals.iter().find(|checked| {
                checked.model == declaration.model && checked.package == declaration.package
            }) else {
                continue;
            };
            match lowering.terminal(&lowering::TerminalInput {
                index,
                model: &declaration.model,
                package: &declaration.package,
                declaration: &checked.declaration,
            }) {
                Ok(key) => lowered_terminals.push((
                    index,
                    (declaration.model.clone(), declaration.package.clone()),
                    key,
                )),
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        // FR-366, FSpec FR-832: each carried type invariant's original
        // level-zero receiver and checked Boolean body, after every function
        // the body may call.
        for (index, invariant) in type_invariants.iter_mut().enumerate() {
            if !type_invariant_carried[index] {
                continue;
            }
            match lowering.type_invariant(invariant) {
                Ok(lowered) => invariant.lowered = Some(lowered),
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        // FR-230, FSpec FR-322 "Timed-model nodes": each `urgent when`
        // predicate's expression node, which its `urgency` node references.
        for model in &mut timed_models {
            let mut lowered = Vec::new();
            for (index, urgency, predicate) in model.urgency_predicates() {
                let timed_model::Urgency::When {
                    context,
                    alternatives,
                    ..
                } = urgency
                else {
                    continue;
                };
                let sites: Vec<_> = predicate
                    .sites
                    .iter()
                    .map(|(site, _)| timed_model::site_location(site))
                    .collect();
                match lowering.timed_state(model.clocks(), context.clone(), alternatives, &sites) {
                    Ok(key) => lowered.push((index, key)),
                    Err(refusal) => {
                        refusals.push(refusal);
                        if cancel.tripped().is_some() {
                            return Err(refusals);
                        }
                    }
                }
            }
            model.set_urgency_predicate_nodes(lowered);
        }
        // FR-230, FSpec FR-322 "Clause nodes": the terms of the guards,
        // resets and time invariants of each model S4 writes whole.
        for model in &mut timed_models {
            if model.unwritten().is_some() {
                continue;
            }
            let Some(source) = self_time_sources
                .iter()
                .position(|source| model.is_timed_by(source))
            else {
                continue;
            };
            let declaration = root(Origin::TypeDeclaration {
                name: time_source_origin(source),
            });
            let name = model.model().to_owned();
            let part_site = |guard: usize, part: usize| {
                timed_model::site_location(&timed_model::guard_part_site(&name, guard, part))
            };
            let invariant_site = |invariant: usize, alternative: usize| {
                timed_model::site_location(&timed_model::invariant_site(
                    &name,
                    invariant,
                    alternative,
                ))
            };
            let input = lowering::TimedClauseInput {
                model,
                clause_locations: &clause_locations,
                declaration: &declaration,
                part_site: &part_site,
                invariant_site: &invariant_site,
            };
            match lowering.timed_clauses(&input) {
                Ok(nodes) => model.set_clause_nodes(nodes),
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        for composite in scope.types().composites() {
            match lowering.composite_node(composite.key()) {
                Ok(node) => {
                    type_nodes.push((
                        node.clone(),
                        identity::CheckedTypeNode::Composite {
                            node,
                            declaration: composite.key(),
                            form: composite.shape().into(),
                        },
                    ));
                }
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        // FR-094: selected model type references root their named units even
        // when no expression reaches a unit-typed member.
        if let Err(refusal) = lowering
            .model_type_unit_nodes(&check::declared_unit_ids(&self_units, &package_unit_ids))
        {
            refusals.push(refusal);
            if cancel.tripped().is_some() {
                return Err(refusals);
            }
        }
        let declared_nominal_nodes: Vec<_> = self_nominal_spans.keys().cloned().collect();
        if let Err(refusal) = lowering.declared_nominal_nodes(&declared_nominal_nodes) {
            refusals.push(refusal);
            if cancel.tripped().is_some() {
                return Err(refusals);
            }
        }
        // FR-092 rule 1: every admitted enum's declaration and member nodes,
        // which enum types and enum literals name by key.
        for enum_binding in scope.enums() {
            if let Err(refusal) = lowering.enum_nodes(enum_binding) {
                refusals.push(refusal);
                if cancel.tripped().is_some() {
                    return Err(refusals);
                }
            }
        }
        // FR-094 "Dimension equivalence": one node per admitted equivalence,
        // whether or not a quantity type names either dimension.
        if let Err(refusal) = lowering.dimension_equivalence_nodes(&self_dimension_equivalences) {
            refusals.push(refusal);
            if cancel.tripped().is_some() {
                return Err(refusals);
            }
        }
        // FR-375: each class catalog, lowered once its protocol clauses'
        // nodes exist; a node no other declaration located takes its one
        // `generated` occurrence at the refinement.
        for checked in &mut refinements {
            let Some(catalog) = checked.class_catalog.as_ref() else {
                continue;
            };
            let location = root(Origin::TypeDeclaration {
                name: refinement_origin(checked.name()),
            });
            match lowering.class_catalog_keys(catalog, &location) {
                Ok(keys) => checked.class_catalog_keys = keys,
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        // FR-375: each refinement's rows, keyed once its catalog is, each
        // row expression located at its own site. A refinement whose
        // catalog names a node not written yet is not emitted, so its rows
        // are not keyed.
        let mut refinement_booleans = std::collections::BTreeMap::new();
        for checked in &mut refinements {
            if checked.class_catalog.is_some() && checked.class_catalog_keys.is_none() {
                continue;
            }
            for row in checked.rows() {
                site_spans.insert(row.site.clone(), row.spans.clone());
            }
            let location = root(Origin::TypeDeclaration {
                name: refinement_origin(checked.name()),
            });
            match lowering.refinement_rows(checked, &location) {
                Ok(rows) => checked.row_keys = Some(rows),
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
            // FR-144: the `Boolean` result bound of the refinement's record.
            match lowering.refinement_result_type(&location) {
                Ok(boolean) => {
                    refinement_booleans.insert(checked.name().to_owned(), boolean);
                }
                Err(refusal) => {
                    refusals.push(refusal);
                    if cancel.tripped().is_some() {
                        return Err(refusals);
                    }
                }
            }
        }
        if !refusals.is_empty() {
            return Err(refusals);
        }
        lowering
            .operation_effect_nodes()
            .map_err(|refusal| vec![refusal])?;
        let generated = lowering::generated_location();
        let lowered = lowering
            .finish(&generated)
            .map_err(|refusal| vec![refusal])?;
        let settled_clause_keys: Option<Vec<filament_exact::NodeKey>> = lowered_clauses
            .iter()
            .map(|clause| {
                clause
                    .as_ref()
                    .and_then(|clause| lowered.resolve_node_ref(&clause.key))
            })
            .collect();
        let settled_temporal_keys: Option<Vec<filament_exact::NodeKey>> = lowered_temporal
            .iter()
            .map(|clause| {
                clause
                    .as_ref()
                    .and_then(|clause| lowered.resolve_node_ref(&clause.key))
            })
            .collect();
        // FR-380: a population node's `Type` occurrences take their ordinals
        // in ascending source order, whichever writer recorded one first.
        occurrences.order_by(
            family::OccurrenceRole::Type,
            &lowered.population_nodes,
            |location| regions.region(location).map(|region| region.start()),
        );
        let parameter_spans = lowered.parameter_spans;
        let source_parameter_nodes = lowered.source_parameter_nodes;
        let checked_node_keys = lowered.checked_node_keys;
        let use_captures = lowered.use_captures;
        // Every clause and attempt lowered above (a failed one refused, and
        // `refusals` is empty here); a slot left empty is an internal fault,
        // never a silent omission.
        let unlowered = || {
            vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]
        };
        let lowered_clauses: Vec<lowering::LoweredClause> = lowered_clauses
            .into_iter()
            .collect::<Option<_>>()
            .ok_or_else(unlowered)?;
        let lowered_attempts: Vec<Vec<lowering::LoweredAttempt>> = lowered_attempts
            .into_iter()
            .map(|lowered| lowered.into_iter().collect::<Option<_>>())
            .collect::<Option<_>>()
            .ok_or_else(unlowered)?;
        let lowered_templates: Vec<Vec<lowering::LoweredAttempt>> = lowered_templates
            .into_iter()
            .map(|lowered| lowered.into_iter().collect::<Option<_>>())
            .collect::<Option<_>>()
            .ok_or_else(unlowered)?;
        // Each contract entry's own checked identity (FR-114 "Outputs"),
        // captured before `lowered_clauses` is consumed below.
        let lowered_clause_keys = settled_clause_keys.ok_or_else(unlowered)?;
        // FR-115: each operation a `pre`/`post` clause or an attempt names,
        // with the frame node lowering bound it to (FR-105, FR-114).
        let clause_frames =
            state_clause_forms
                .iter()
                .zip(&lowered_clauses)
                .filter_map(|(form, lowered)| {
                    Some((form.operation.as_ref()?, lowered.binding.as_ref()?))
                });
        let attempt_frames = protocol_bindings
            .iter()
            .zip(&lowered_attempts)
            .flat_map(|(bindings, lowered)| bindings.iter().zip(lowered))
            .map(|(bound, lowered)| (&bound.operation, &lowered.binding));
        // FR-381: a compensation template names its operation too, bound to the
        // same one anchor and frame node, so a requirement record may reference
        // an operation only a template names.
        let template_frames =
            checked_protocols
                .iter()
                .zip(&lowered_templates)
                .flat_map(|(checked, lowered)| {
                    checked
                        .obligations
                        .compensations
                        .iter()
                        .zip(lowered)
                        .map(|(template, lowered)| (&template.operation, &lowered.binding))
                });
        let operation_frames =
            operation_frames(clause_frames.chain(attempt_frames).chain(template_frames));
        // FR-094: `check` is the model correspondence's only writer; it
        // holds exactly the model declaration nodes lowering keyed, and a
        // conflicting entry refused the lowering above (FR-303).
        let (
            semantic_graph,
            mut equality_producer_data,
            mut equality_producer_identities,
            mut dispatch_producer_decisions,
            model_correspondence,
            identities,
            binders,
            mut lowered_protocol_members,
            lowered_related_renames,
            mut related_canonical_positions,
        ) = (
            lowered.graph,
            lowered.equality_producer_data,
            lowered.equality_producer_identities,
            lowered.dispatch_producer_decisions,
            lowered.correspondence,
            lowered.functions,
            lowered.binders,
            lowered.protocol_members,
            lowered.related_renames,
            lowered.related_canonical_positions,
        );
        // Source slots retain every authored clause. Attach the positions
        // captured by the canonical sort, never a lookup by alias or key.
        for checked in &mut checked_protocols {
            checked.terminal_node = lowered_protocol_members
                .get(&checked.name)
                .and_then(|members| members.terminal.clone());
            let mut ordinals = BTreeMap::new();
            for related in &mut checked.slots.related {
                let ordinal = ordinals.entry(related.node).or_insert(0usize);
                let key = (checked.name.clone(), related.node);
                let Some(position) = related_canonical_positions
                    .get(&key)
                    .and_then(|positions| positions.get(*ordinal))
                else {
                    return Err(vec![SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UncheckedProtocolFact,
                        ))),
                    }]);
                };
                related.canonical_index = Some(*position);
                *ordinal += 1;
            }
            for (node, count) in ordinals {
                if related_canonical_positions
                    .remove(&(checked.name.clone(), node))
                    .is_none_or(|positions| positions.len() != count)
                {
                    return Err(vec![SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UncheckedProtocolFact,
                        ))),
                    }]);
                }
            }
        }
        if !related_canonical_positions.is_empty() {
            return Err(vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UncheckedProtocolFact,
                ))),
            }]);
        }
        // FSpec FR-322-AC-388: a `related` end is named by its record's
        // position in the emitted array, which lowering fixed by sorting and
        // collapsing the records. Locate the end under that name now, in its
        // checked body, its recorded occurrences and its expression
        // bindings, so every route reads one `Location`.
        let related_renames: BTreeMap<String, String> = lowered_related_renames
            .into_iter()
            .filter_map(|(location, name)| match location.origin {
                Origin::TypeDeclaration { name: held } => Some((held, name)),
                _ => None,
            })
            .collect();
        if !related_renames.is_empty() {
            let moved = |location: &Location| match &location.origin {
                Origin::TypeDeclaration { name } => related_renames.get(name).map(|renamed| {
                    Location::at(
                        Origin::TypeDeclaration {
                            name: renamed.clone(),
                        },
                        &location.path(),
                    )
                }),
                _ => None,
            };
            occurrences.relocate(moved);
            equality_producer_data = relocate_application_rows(equality_producer_data, moved);
            for identity in equality_producer_identities.values_mut() {
                identity.relocate(moved);
            }
            equality_producer_identities =
                relocate_application_rows(equality_producer_identities, moved);
            dispatch_producer_decisions =
                relocate_application_rows(dispatch_producer_decisions, moved);
            // Duplicate authored `related by` rows that canonicalize to the
            // same emitted record share one source occurrence, just as the
            // lowering's canonical record array does.
            let canonical_related_sites: BTreeSet<_> = related_renames.values().cloned().collect();
            occurrences.deduplicate_locations(|location| match &location.origin {
                Origin::TypeDeclaration { name } => canonical_related_sites.contains(name),
                _ => false,
            });
            for checked in &mut checked_protocols {
                for related in &mut checked.slots.related {
                    for end in &mut related.ends {
                        end.relocate(moved);
                    }
                }
            }
            for members in lowered_protocol_members.values_mut() {
                for expression in &mut members.expressions {
                    if let Some(location) = moved(&expression.location) {
                        expression.location = location;
                    }
                }
            }
            for (held, renamed) in &related_renames {
                if let Some(spans) = site_spans.remove(held) {
                    site_spans.entry(renamed.clone()).or_insert(spans);
                }
            }
        }
        // FR-218: bind each already-checked predicate join to its function
        // node key after the function declarations have been lowered.
        for checked_index in protocol_places.iter().flatten().copied() {
            let Some(checked) = checked_protocols.get_mut(checked_index) else {
                return Err(vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]);
            };
            for pending in std::mem::take(&mut checked.pending_predicate_joins) {
                let identity = identities.get(pending.function).cloned().flatten();
                let Some(identity) = identity else {
                    return Err(vec![SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UnkeyableRequirements,
                        ))),
                    }]);
                };
                checked.parallels.push(CheckedParallel {
                    node: pending.node,
                    policy: CheckedJoinPolicy::Predicate { function: identity },
                    joined: pending.joined,
                    outstanding: pending.outstanding,
                });
            }
            checked.parallels.sort_by_key(|parallel| parallel.node.0);
        }
        // ADR-012 §13.5, ADR-011 E7: exactly one record per claim site,
        // keyed by the `expression` occurrence recorded at the site's own
        // location (ADR-013 O-07). A claim that cannot be keyed is a fault,
        // never an omission.
        let mut requirements = claims::key_claims(claims, &occurrences, &semantic_graph, &binders)
            .map_err(|fault| {
                vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(fault))),
                }]
            })?;
        // FR-146 "Claim extent": the populations each operation's contract
        // clauses range over, which its refinement `Step` records add.
        let mut contract_populations: BTreeMap<
            (filament_exact::EffectiveId, String),
            std::collections::BTreeSet<state_clause::PopulationDomain>,
        > = BTreeMap::new();
        // ... and the populations each clause ranges over, by its node, which
        // a hypothesis adds to every record.
        let mut clause_populations: BTreeMap<
            filament_exact::NodeKey,
            std::collections::BTreeSet<state_clause::PopulationDomain>,
        > = BTreeMap::new();
        // FR-104 "Requirements": one `operation-contract` record per clause,
        // keyed by its `claim` occurrence, and one per frame of an operation
        // a `pre` or `post` clause names, keyed by the frame node's own
        // occurrence.
        let state_clauses = state_clause_forms
            .into_iter()
            .zip(typed_clauses)
            .zip(lowered_clauses)
            .enumerate()
            .map(|(index, ((form, typed), lowered))| {
                let clause_key = &lowered_clause_keys[index];
                let location = clause_location(index, &form.name);
                let unkeyable = || {
                    vec![SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UnkeyableRequirements,
                        ))),
                    }]
                };
                let claim = occurrences
                    .first_origin(clause_key, family::OccurrenceRole::Claim, |at| {
                        *at == location
                    })
                    .ok_or_else(unkeyable)?;
                let claims = state_clause::ProtocolClauseFamily::requirements(&typed);
                let ranged: Vec<_> = claims
                    .iter()
                    .filter(|claim| claim.subject == state_clause::ClaimSubject::Clause)
                    .flat_map(|claim| claim.populations.iter().cloned())
                    .collect();
                if let Some(operation) = &form.operation {
                    contract_populations
                        .entry(state_clause::operation_reference(operation))
                        .or_default()
                        .extend(ranged.iter().cloned());
                }
                clause_populations
                    .entry(clause_key.clone())
                    .or_default()
                    .extend(ranged);
                let keyed = state_clause::clause_records(
                    &typed,
                    &claims,
                    &form,
                    &lowered,
                    clause_key,
                    &claim,
                    scope.types(),
                    limits.nodes(),
                    &location,
                )
                .map_err(|refusal| vec![refusal])?;
                for state_clause::KeyedClaim {
                    node,
                    origin,
                    record,
                } in keyed
                {
                    match requirements.entry(OccurrenceKey::new(claims::wire(node.clone()), origin))
                    {
                        std::collections::hash_map::Entry::Vacant(slot) => {
                            slot.insert(record);
                        }
                        // Every clause naming one operation keys the same
                        // frame record; any other collision is a fault.
                        std::collections::hash_map::Entry::Occupied(existing)
                            if node != *clause_key && *existing.get() == record => {}
                        std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
                    }
                }
                Ok(CheckedStateClause {
                    name: form.name,
                    kind: form.kind,
                    context: form.context,
                    operation: form.operation,
                    parameters: typed.parameters,
                    body: typed.body,
                    slots: typed.slots,
                    observations: typed.observations,
                    identity: clause_key.clone(),
                    claim,
                    spans: form.spans,
                    has_result: typed.has_result,
                    bounds: typed.bounds,
                    presence_only_postcondition: form.presence_only_postcondition,
                })
            })
            .collect::<Result<Vec<_>, Vec<SemanticCheckRefusal>>>()?;
        // FR-220: each attempt inside a `parallel` classified as a load, a
        // store, a read-modify-write or local over the places its enclosing
        // `parallel` controls share, with its ordering admitted and, under a
        // weak default, its shape.
        if let Some(views) = access_views {
            let model = crate::model::state::StateModel::from_views(
                views,
                scope.types(),
                crate::model::accounting::ModelNormalizationLimits::default(),
            );
            let mut access_refusals = Vec::new();
            for (index, protocol) in self_protocols.iter().enumerate() {
                let Some(checked_index) = protocol_places.get(index).copied().flatten() else {
                    continue;
                };
                let (Some(checked), Some(bound)) = (
                    checked_protocols.get(checked_index),
                    protocol_bindings.get(checked_index),
                ) else {
                    continue;
                };
                let classified = protocol_memory::classify(protocol, checked, bound, |binding| {
                    let declaring = binding.operation.declaring.clone();
                    let arguments: Vec<(String, filament_exact::EffectiveId)> = binding
                        .operation
                        .declaration
                        .parameters()
                        .iter()
                        .filter_map(|(name, value_type)| {
                            footprint::parameter_target(value_type)
                                .map(|target| (name.clone(), target))
                        })
                        .collect();
                    footprint::derive_from(
                        scope.types(),
                        &state_clauses,
                        &model,
                        None,
                        None,
                        footprint::Operation {
                            receiver_type: binding.receiver.clone(),
                            declaring,
                            operation: &binding.operation.declaration,
                            arguments: &arguments,
                        },
                        &|_| true,
                    )
                });
                match classified {
                    Ok(accesses) => {
                        if let Some(checked) = checked_protocols.get_mut(index) {
                            checked.memory.accesses = accesses;
                        }
                    }
                    Err(found) => {
                        access_refusals.extend(found.into_iter().map(|(_, refusal)| refusal));
                    }
                }
            }
            if !access_refusals.is_empty() {
                return Err(access_refusals);
            }
        }
        // FR-337: each emitted temporal clause's node, its `claim`
        // occurrence and its `over` node; FR-326 "Requirement record": its
        // `temporal-satisfaction` record, keyed by that occurrence.
        if lowered_temporal.len() != checked_temporal.len()
            || lowered_temporal.iter().any(Option::is_none)
        {
            return Err(unlowered());
        }
        if lowered_hyper.len() != checked_hyper.len() {
            return Err(unlowered());
        }
        if lowered_finite_hyper.len() != checked_finite_hyper.len() {
            return Err(unlowered());
        }
        if lowered_relations.len() != checked_relations.len() {
            return Err(unlowered());
        }
        if lowered_state_graph.len() != checked_state_graph_claims.len() {
            return Err(unlowered());
        }
        if lowered_syntheses.len() != checked_syntheses.len() {
            return Err(unlowered());
        }
        let lowered_probabilistic = lowered_probabilistic.ok_or_else(unlowered)?;
        // FR-488 "Outputs": each hyper clause carries its `claim`
        // occurrence, the `clause` of FR-315's `HyperProductIdentity`.
        // The sites no declared form spans (slots, conjunct slots, skipped
        // operations) are located at their conjunct or clause.
        for (index, clause) in checked_hyper.iter().enumerate() {
            use hyper_clause::lowering::{hyper_site, Site};
            for slot in 0..clause.atom_slots().len() {
                type_spans.insert(hyper_site(index, Site::Slot(slot)), clause.span());
            }
            for skipped in 0..clause.align_skip().len() {
                type_spans.insert(hyper_site(index, Site::AlignSkip(skipped)), clause.span());
            }
            for (quantifier, spans) in clause.fairness_spans().iter().enumerate() {
                for (constraint, span) in spans.iter().enumerate() {
                    type_spans.insert(
                        hyper_site(index, Site::Fairness(quantifier, constraint)),
                        *span,
                    );
                }
            }
            for (part, at) in clause.conjuncts() {
                let (conjunct, make): (_, fn(usize, usize) -> Site) = match part {
                    hyper_clause::MatchPart::Universal => {
                        (clause.mu_universal().get(at), Site::UniversalSlot)
                    }
                    hyper_clause::MatchPart::Existential => {
                        (clause.mu_existential().get(at), Site::ExistentialSlot)
                    }
                };
                let Some(conjunct) = conjunct else { continue };
                for slot in 0..conjunct.slots().len() {
                    type_spans.insert(hyper_site(index, make(at, slot)), conjunct.span());
                }
            }
        }
        for (finite_index, clause) in checked_finite_hyper.iter().enumerate() {
            use hyper_clause::lowering::{hyper_site, Site};
            let index = checked_hyper.len() + finite_index;
            type_spans.insert(hyper_site(index, Site::Claim), clause.span());
            type_spans.insert(hyper_site(index, Site::FiniteDomain), clause.span());
            site_spans.insert(
                format!("finite hyper {} body", clause.name()),
                clause.body_spans().clone(),
            );
            for slot in 0..clause.body_parameters().len() {
                type_spans.insert(hyper_site(index, Site::FiniteSlot(slot)), clause.span());
            }
        }
        for (index, relation) in checked_relations.iter().enumerate() {
            type_spans.insert(
                hyper_clause::lowering::hyper_site(
                    index,
                    hyper_clause::lowering::Site::Relation(index),
                ),
                relation.span(),
            );
            type_spans.insert(
                hyper_clause::lowering::hyper_site(
                    index,
                    hyper_clause::lowering::Site::RelationBody(index),
                ),
                relation.span(),
            );
            site_spans.insert(
                format!("relation {} body", relation.name()),
                relation.body_spans().clone(),
            );
            for execution in 0..relation.executions().len() {
                type_spans.insert(
                    hyper_clause::lowering::hyper_site(
                        index,
                        hyper_clause::lowering::Site::RelationExecution(index, execution),
                    ),
                    relation.span(),
                );
            }
        }
        // FR-411: each terminal node's `claim` occurrence, the key a reader of
        // the emitted package finds the declaration's node by.
        for (index, (model, package), key) in &lowered_terminals {
            let location = lowering::terminal_location(*index, lowering::TerminalSite::Claim);
            let claim = occurrences
                .first_origin(key, family::OccurrenceRole::Claim, |at| *at == location)
                .ok_or_else(|| {
                    vec![SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UnkeyableRequirements,
                        ))),
                    }]
                })?;
            if let Some(checked) = terminals
                .iter_mut()
                .find(|checked| checked.model == *model && checked.package == *package)
            {
                checked.occurrence =
                    Some(OccurrenceKey::new(claims::wire(key.clone()), claim.clone()));
            }
        }
        let hyper_nodes = checked_hyper
            .into_iter()
            .zip(&lowered_hyper)
            .enumerate()
            .map(|(index, (checked, lowered))| {
                let location = hyper_clause::lowering::hyper_location(
                    index,
                    hyper_clause::lowering::Site::Claim,
                );
                let claim = occurrences
                    .first_origin(&lowered.key, family::OccurrenceRole::Claim, |at| {
                        *at == location
                    })
                    .ok_or_else(|| {
                        vec![SemanticCheckRefusal {
                            location: location.clone(),
                            cause: Box::new(CheckCause::InternalFault(Box::new(
                                KeyFault::UnkeyableRequirements,
                            ))),
                        }]
                    })?;
                Ok(checked
                    .assembled_at(OccurrenceKey::new(claims::wire(lowered.key.clone()), claim)))
            })
            .collect::<Result<Vec<_>, Vec<SemanticCheckRefusal>>>()?;
        let finite_hyper_nodes = checked_finite_hyper
            .into_iter()
            .zip(&lowered_finite_hyper)
            .enumerate()
            .map(|(finite_index, (checked, lowered))| {
                let location = hyper_clause::lowering::hyper_location(
                    hyper_nodes.len() + finite_index,
                    hyper_clause::lowering::Site::Claim,
                );
                let claim = occurrences
                    .first_origin(&lowered.key, family::OccurrenceRole::Claim, |at| {
                        *at == location
                    })
                    .ok_or_else(|| {
                        vec![SemanticCheckRefusal {
                            location: location.clone(),
                            cause: Box::new(CheckCause::InternalFault(Box::new(
                                KeyFault::UnkeyableRequirements,
                            ))),
                        }]
                    })?;
                Ok(checked.assembled_at(
                    lowered.key.clone(),
                    OccurrenceKey::new(claims::wire(lowered.key.clone()), claim),
                ))
            })
            .collect::<Result<Vec<_>, Vec<SemanticCheckRefusal>>>()?;
        // FR-410 "Outputs": each state-graph claim carries its `claim`
        // occurrence; FR-165 "Requirement record": its
        // `temporal-satisfaction` record, keyed by that occurrence.
        let mut state_graph_nodes = Vec::with_capacity(checked_state_graph_claims.len());
        for (index, (checked, lowered)) in checked_state_graph_claims
            .into_iter()
            .zip(&lowered_state_graph)
            .enumerate()
        {
            let location =
                state_graph_claim::state_graph_location(index, state_graph_claim::Site::Claim);
            let unkeyable = || {
                vec![SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]
            };
            let claim = occurrences
                .first_origin(&lowered.key, family::OccurrenceRole::Claim, |at| {
                    *at == location
                })
                .ok_or_else(unkeyable)?;
            let (from, target) = checked.node_predicates();
            let objects: std::collections::BTreeSet<_> = from
                .into_iter()
                .chain([target])
                .filter_map(state_graph_claim::CheckedStatePredicate::body)
                .flat_map(references::body_objects)
                .collect();
            let record = claims::RequirementRecord::unguarded(
                checked
                    .claim()
                    .requirements(claims::wire(lowered.key.clone())),
                ValueType::Boolean,
                claims::wire(lowered.boolean.clone()),
                references::ModelReferences::new(objects, [], None),
            );
            match requirements.entry(OccurrenceKey::new(
                claims::wire(lowered.key.clone()),
                claim.clone(),
            )) {
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(record);
                }
                std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
            }
            state_graph_nodes.push(
                checked.assembled_at(OccurrenceKey::new(claims::wire(lowered.key.clone()), claim)),
            );
        }
        // FR-498 "Outputs": each probabilistic claim carries its node's one
        // `claim` occurrence.
        let mut probabilistic_model = probabilistic_model;
        for (reward, function) in probabilistic_model
            .rewards_mut()
            .iter_mut()
            .zip(lowered_rewards)
        {
            reward.set_function(function);
        }
        for (claim, (key, over_node, statement)) in probabilistic_model
            .claims_mut()
            .iter_mut()
            .zip(lowered_probabilistic)
        {
            let location = claim.declaration_location();
            let origin = occurrences
                .first_origin(&key, family::OccurrenceRole::Claim, |at| *at == location)
                .ok_or_else(|| {
                    vec![SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UnkeyableRequirements,
                        ))),
                    }]
                })?;
            claim.occurrence = Some(OccurrenceKey::new(claims::wire(key), origin));
            if let Some(over) = &mut claim.over {
                over.node = over_node;
            }
            claim.statement = Some(statement);
        }
        let lowered_temporal = lowered_temporal
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(unlowered)?;
        let settled_temporal_keys = settled_temporal_keys.ok_or_else(unlowered)?;
        let temporal_clauses = checked_temporal
            .into_iter()
            .zip(lowered_temporal)
            .zip(settled_temporal_keys)
            .map(|(((index, checked, conditions), lowered), temporal_key)| {
                let location = lowering::temporal_location(index, lowering::TemporalSite::Claim);
                let unkeyable = || {
                    vec![SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UnkeyableRequirements,
                        ))),
                    }]
                };
                let claim = occurrences
                    .first_origin(&temporal_key, family::OccurrenceRole::Claim, |at| {
                        *at == location
                    })
                    .ok_or_else(unkeyable)?;
                let named_scope =
                    NamedScope::of(&models, &scope, self_source_owners.get(checked.name()));
                let objects: std::collections::BTreeSet<_> = conditions
                    .all()
                    .flat_map(|condition| references::body_objects(condition.body.root()))
                    .collect();
                // FR-391 "Requirements": every unbounded population a `holds`
                // atom names is a domain of the clause's record.
                let named_keys = {
                    let mut domains = std::collections::BTreeSet::new();
                    for condition in conditions.all() {
                        domains.extend(
                            state_clause::named_domains(condition.body.root(), &named_scope)
                                .into_iter()
                                .map(|(domain, _)| domain)
                                .filter(|domain| domain.maximum.is_none()),
                        );
                    }
                    domains
                        .into_iter()
                        .map(|domain| population_domain_key(&object_types, &object_nodes, domain))
                        .collect::<Result<Vec<_>, _>>()
                };
                for claimed in temporal_clause::TemporalTraceFamily::requirements(&checked) {
                    let extent = claimed
                        .populations()
                        .iter()
                        .map(|domain| {
                            population_domain_key(&object_types, &object_nodes, domain.clone())
                        })
                        .collect::<Result<Vec<_>, _>>()
                        .and_then(|populations| {
                            claimed.requirements(
                                claims::wire(temporal_key.clone()),
                                &lowered
                                    .parameters
                                    .iter()
                                    .cloned()
                                    .map(claims::wire)
                                    .collect::<Vec<_>>(),
                                &populations,
                                named_keys.as_ref().map_err(Clone::clone)?,
                            )
                        })
                        .map_err(|fault| {
                            vec![SemanticCheckRefusal {
                                location: location.clone(),
                                cause: Box::new(CheckCause::InternalFault(Box::new(
                                    KeyFault::StageFault(fault),
                                ))),
                            }]
                        })?;
                    // FR-243: a clause over a timed subject, `dense` or
                    // `tick`, is EN-6's item.
                    let record = claims::RequirementRecord::unguarded(
                        if checked.timed() {
                            extent.over_timed()
                        } else {
                            extent
                        },
                        ValueType::Boolean,
                        claims::wire(lowered.boolean.clone()),
                        references::ModelReferences::new(objects.clone(), [], None),
                    );
                    match requirements.entry(OccurrenceKey::new(
                        claims::wire(temporal_key.clone()),
                        claim.clone(),
                    )) {
                        std::collections::hash_map::Entry::Vacant(slot) => {
                            slot.insert(record);
                        }
                        std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
                    }
                }
                Ok(TemporalClauseNode {
                    clause: checked,
                    identity: temporal_key,
                    claim,
                    over: lowered.over,
                    formula_nodes: lowered.formula_nodes,
                    guard: conditions
                        .guard
                        .map(|condition| (condition.body, condition.slots)),
                    captures: conditions
                        .captures
                        .into_iter()
                        .map(|condition| (condition.body, condition.slots))
                        .collect(),
                    conditions: conditions
                        .holds
                        .into_iter()
                        .map(|(atom, condition)| (atom, (condition.body, condition.slots)))
                        .collect(),
                    aggregates: conditions
                        .aggregates
                        .into_iter()
                        .map(|(atom, aggregate)| {
                            (
                                atom,
                                CheckedAggregateConditions {
                                    value: aggregate
                                        .value
                                        .map(|condition| (condition.body, condition.slots)),
                                    filter: aggregate
                                        .filter
                                        .map(|condition| (condition.body, condition.slots)),
                                    predicate: aggregate
                                        .predicate
                                        .map(|condition| (condition.body, condition.slots)),
                                    threshold: (
                                        aggregate.threshold.body,
                                        aggregate.threshold.slots,
                                    ),
                                },
                            )
                        })
                        .collect(),
                })
            })
            .collect::<Result<Vec<_>, Vec<SemanticCheckRefusal>>>()?;
        // FR-447 "The provider request": one `temporal-satisfaction` record
        // per checked hybrid claim, keyed by the claim's `claim` occurrence,
        // carrying the hybrid-dynamics requirement every hybrid claim has
        // (every checked hybrid model has a `Hybrid` variable).
        let mut hybrid_claim_sites = Vec::with_capacity(lowered_hybrid_claims.len());
        for (index, lowered) in lowered_hybrid_claims {
            let location = lowering::hybrid_location(lowering::HybridSite::Claim(index));
            let unkeyable = || {
                vec![SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]
            };
            let claim = occurrences
                .first_origin(&lowered.key, family::OccurrenceRole::Claim, |at| {
                    *at == location
                })
                .ok_or_else(unkeyable)?;
            let checked_claim = checked_hybrid_claim_list.get(index).ok_or_else(unkeyable)?;
            let declared = self_hybrid_claims.get(index).ok_or_else(unkeyable)?;
            hybrid_claim_sites.push(ClauseSite {
                identity: lowered.key.clone(),
                claim: claim.clone(),
                name: declared.form.name.name.clone(),
                span: declared.span,
            });
            let bounded = checked_claim.horizon.is_some();
            // The class S3 recorded for each variable; the request label is
            // read from it, never classified again (FR-250).
            let hybrid_dynamics = checked_hybrid_models
                .get(checked_claim.model.get())
                .ok_or_else(unkeyable)?
                .variables
                .iter()
                .any(|variable| variable.class == hybrid::VariableClass::Hybrid);
            let mut domains = std::collections::BTreeMap::new();
            if !bounded {
                domains.insert(
                    filament_semantic_value::bound::DomainKey::Node {
                        node: claims::wire(lowered.key.clone()),
                        path: Vec::new(),
                    },
                    fsl_foundation::bound::DomainKind::InfiniteTrace,
                );
            }
            let requirement = crate::family::Requirements::new(
                crate::check::Capability::TemporalSatisfaction,
                crate::family::ClaimExtent::from_domains(domains),
            );
            let record = claims::RequirementRecord::unguarded(
                if hybrid_dynamics {
                    requirement.with_hybrid_dynamics()
                } else {
                    requirement
                },
                ValueType::Boolean,
                claims::wire(lowered.boolean),
                references::ModelReferences::new(Default::default(), [], None),
            );
            match requirements.entry(OccurrenceKey::new(claims::wire(lowered.key), claim.clone())) {
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(record);
                }
                std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
            }
        }
        // FR-144 "Requirement record and request": one `temporal-satisfaction`
        // record per refinement the package emits, keyed by the `declaration`
        // occurrence of its V2 node (FSpec FR-375), with the TP-5 form. A
        // refinement the V2 slice does not emit is refused below unless a
        // test asked for its package unwritten, and then has no node to key.
        for checked in &mut refinements {
            if !checked.v2_emittable() {
                continue;
            }
            let location = root(Origin::TypeDeclaration {
                name: refinement_origin(checked.name()),
            });
            let unkeyable = || {
                vec![SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]
            };
            let emission = checked.v2_emission().map_err(|_| unkeyable())?;
            let node = claims::wire(emission.identity.clone());
            let boolean = refinement_booleans
                .get(checked.name())
                .cloned()
                .ok_or_else(unkeyable)?;
            let occurrence = OccurrenceKey::new(
                node.clone(),
                filament_exact::Origin::new(filament_exact::Role::new("declaration"), 0),
            );
            // FR-430: a refinement whose concrete model is `time dense` is
            // EN-6's item. EN-6's refinement product reads only a dense
            // concrete subject, so a `tick` refinement is not marked and
            // goes to the explicit-state engines.
            let concrete = models.iter().find(|model| {
                model.alias() == Some(checked.concrete_model())
                    && model.selection() == checked.concrete_model_selection()
            });
            let dense = self_time_sources.iter().any(|source| {
                concrete.is_some_and(|model| source.times(model))
                    && source.source == TimeSourceKind::Dense
            });
            let wanted = checked.requirements(node);
            let record = claims::RequirementRecord::unguarded(
                if dense { wanted.over_timed() } else { wanted },
                ValueType::Boolean,
                claims::wire(boolean.clone()),
                references::ModelReferences::new(Default::default(), [], None),
            );
            // Two refinements of one meaning share one node and so one
            // record; S4 refuses the pair naming both (FR-375).
            match requirements.entry(occurrence.clone()) {
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(record);
                }
                std::collections::hash_map::Entry::Occupied(slot) if *slot.get() == record => {}
                std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
            }
            checked.requirement = Some(occurrence);
            // FR-146: the per-step simulation records beside it, each keyed
            // by its O-07 `generated` occurrence at the refinement node.
            let object_node = |object: filament_exact::EffectiveId| {
                object_node_of(&object_types, &object_nodes, object)
            };
            let inputs = step_simulation::ExtentInputs {
                node: emission.identity,
                boolean,
                contracts: &contract_populations,
                clauses: &clause_populations,
                object_node: &object_node,
                types: scope.types(),
                position_limit: limits.nodes(),
                location: &location,
            };
            let written = step_simulation::simulation_records(checked, &state_clauses, &inputs)
                .map_err(|refusal| vec![refusal])?;
            let mut entries = Vec::with_capacity(written.len());
            for (entry, record) in written {
                match requirements.entry(entry.occurrence().clone()) {
                    std::collections::hash_map::Entry::Vacant(slot) => {
                        slot.insert(record);
                    }
                    std::collections::hash_map::Entry::Occupied(slot) if *slot.get() == record => {}
                    std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
                }
                entries.push(entry);
            }
            checked.simulations = entries;
        }
        // FR-114 "Requirements": one `operation-contract` record
        // per attempt's frame, keyed by the frame node's own occurrence,
        // computed by the same `state_clause::frame_record` a `pre`/`post`
        // clause's frame claim uses (SR-770 FND-003), so an attempt and a
        // clause naming one operation always build equal records and the
        // dedup below keeps one (FR-104-AC-5's rule extended to attempts,
        // FR-114-AC-1: "exactly one operation-contract record for the
        // frame"). FR-114 "Outputs": each attempt, fully checked -- its
        // operation's anchor and frame node identity, and each `contracts`
        // entry's own checked state-clause identity.
        for (((bindings, lowered), locations), checked) in protocol_bindings
            .iter()
            .zip(&lowered_attempts)
            .zip(&attempt_locations)
            .zip(checked_protocols.iter_mut())
        {
            let mut attempts = Vec::with_capacity(bindings.len());
            let mut recommendations = Vec::new();
            for ((bound, lowered_attempt), location) in bindings.iter().zip(lowered).zip(locations)
            {
                let unkeyable = || {
                    vec![SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::InternalFault(Box::new(
                            KeyFault::UnkeyableRequirements,
                        ))),
                    }]
                };
                let lowering::OperationBinding {
                    anchor,
                    frame,
                    frame_origin,
                } = lowered_attempt.binding.clone();
                let populations: Vec<(state_clause::PopulationDomain, filament_exact::NodeKey)> =
                    bound
                        .frame_population
                        .clone()
                        .zip(lowered_attempt.population_object.clone())
                        .into_iter()
                        .collect();
                let record = state_clause::frame_record(
                    &bound.operation,
                    frame.clone(),
                    &populations,
                    lowered_attempt.boolean.clone(),
                    scope.types(),
                    limits.nodes(),
                    location,
                )
                .map_err(|refusal| vec![refusal])?;
                match requirements.entry(OccurrenceKey::new(
                    claims::wire(frame.clone()),
                    frame_origin,
                )) {
                    std::collections::hash_map::Entry::Vacant(slot) => {
                        slot.insert(record);
                    }
                    std::collections::hash_map::Entry::Occupied(existing)
                        if *existing.get() == record => {}
                    std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
                }
                let contracts = bound
                    .contracts
                    .iter()
                    .map(|&index| lowered_clause_keys.get(index).cloned())
                    .collect::<Option<Vec<_>>>()
                    .ok_or_else(unkeyable)?;
                let form = self_protocols
                    .iter()
                    .find(|protocol| protocol.name.name == checked.name)
                    .and_then(|protocol| {
                        protocol.attempts.iter().find(|form| {
                            form.declaration == bound.declaration && form.recommendation
                        })
                    });
                if let Some(form) = form {
                    recommendations.push(protocol_clause::CheckedRecommendation {
                        declaration: bound.declaration,
                        role: form.role.name.clone(),
                        operation: bound.operation.clone(),
                        receiver: bound.receiver.clone(),
                        anchor,
                        contracts,
                    });
                    continue;
                }
                attempts.push(protocol_clause::CheckedAttempt {
                    declaration: bound.declaration,
                    operation: bound.operation.clone(),
                    receiver: bound.receiver.clone(),
                    anchor,
                    frame,
                    contracts,
                });
            }
            checked.attempts = attempts;
            checked.recommendations = recommendations;
        }
        // FR-381 "Compensation registration": each template bound to its
        // operation's one anchor and frame node, with the one frame record
        // FR-114 keys at the frame (equal for every attempt, clause and
        // template naming the operation, so the entry is kept once).
        for ((checked, lowered), locations) in checked_protocols
            .iter_mut()
            .zip(&lowered_templates)
            .zip(&template_locations)
        {
            let mut bindings = Vec::with_capacity(lowered.len());
            for ((template, lowered_template), location) in checked
                .obligations
                .compensations
                .iter()
                .zip(lowered)
                .zip(locations)
            {
                let lowering::OperationBinding {
                    anchor,
                    frame,
                    frame_origin,
                } = lowered_template.binding.clone();
                let populations: Vec<(state_clause::PopulationDomain, filament_exact::NodeKey)> =
                    template
                        .frame_population
                        .clone()
                        .zip(lowered_template.population_object.clone())
                        .into_iter()
                        .collect();
                let record = state_clause::frame_record(
                    &template.operation,
                    frame.clone(),
                    &populations,
                    lowered_template.boolean.clone(),
                    scope.types(),
                    limits.nodes(),
                    location,
                )
                .map_err(|refusal| vec![refusal])?;
                match requirements.entry(OccurrenceKey::new(
                    claims::wire(frame.clone()),
                    frame_origin,
                )) {
                    std::collections::hash_map::Entry::Vacant(slot) => {
                        slot.insert(record);
                    }
                    std::collections::hash_map::Entry::Occupied(existing)
                        if *existing.get() == record => {}
                    std::collections::hash_map::Entry::Occupied(_) => {
                        return Err(vec![SemanticCheckRefusal {
                            location: location.clone(),
                            cause: Box::new(CheckCause::InternalFault(Box::new(
                                KeyFault::UnkeyableRequirements,
                            ))),
                        }]);
                    }
                }
                bindings.push(protocol_clause::CheckedOperationNodes { anchor, frame });
            }
            checked.compensation_operations = bindings;
        }
        let functions = CheckedFunctions::new(
            drafts
                .into_iter()
                .zip(identities)
                .zip(function_formed)
                .filter_map(|(((signature, body, _), identity), formed_units)| {
                    Some((
                        signature,
                        CheckedFunction {
                            identity: identity?,
                            body: body.body,
                            slots: body.slots,
                            formed_units,
                        },
                    ))
                })
                .collect(),
        );
        let evaluator_functions = evaluator_functions(&functions);
        let mut unwritten = Vec::new();
        if !self_emit_unwritten_refinements {
            unwritten.extend(self_refinements.iter().filter_map(|declaration| {
                // FR-136-AC-12: a subject without exactly one state machine is
                // refused by name before the generic not-emitted refusal. S3
                // checked every declaration (an unchecked one refused above
                // and returned), so a declaration with no checked refinement
                // is a broken invariant, never a silent not-emitted.
                let Some(checked) = refinements
                    .iter()
                    .find(|checked| checked.name() == declaration.form.name.name)
                else {
                    return Some(SemanticCheckRefusal {
                        location: Location::root(Origin::Expression),
                        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "S3",
                                "refinement-declaration-checked",
                            ),
                        )))),
                    });
                };
                (!checked.v2_emittable()).then(|| {
                    refinement::not_emitted(
                        declaration.form.name.name.clone(),
                        declaration.form.span,
                    )
                })
                // `None` means this checked declaration is included by the
                // current V2 emission slice.
            }));
        }
        if !self_emit_unwritten_timed_members {
            unwritten.extend(timed_models.iter().filter_map(timed_model::not_emitted));
        }
        if !unwritten.is_empty() {
            return Err(unwritten);
        }
        let protocol_classes = self_protocols
            .iter()
            .enumerate()
            .filter_map(|(source_index, form)| {
                let checked_index = protocol_places.get(source_index).copied().flatten()?;
                Some((
                    form,
                    protocol_bindings.get(checked_index)?,
                    checked_protocols.get(checked_index)?,
                ))
            })
            .map(|(form, attempts, checked)| {
                let mut classes =
                    refinement::ProtocolClasses::of(form, checked, attempts, scope.types());
                if let Some(keys) = lowered_protocol_members
                    .iter()
                    .find(|(name, _)| *name == &form.name.name)
                    .map(|(_, keys)| keys)
                {
                    let mut binder_type_nodes = BTreeMap::new();
                    for binder in &keys.binders {
                        if let Some(introducing) = binder.introducing {
                            binder_type_nodes
                                .entry(introducing)
                                .or_insert_with(Vec::new)
                                .push(binder.semantic_type.clone());
                        }
                    }
                    classes.binder_type_nodes = Some(binder_type_nodes);
                    classes.trigger_type_nodes = match &form.activation {
                        fsl_forms::ActivationForm::Each { parameter, .. } => Some(
                            keys.binders
                                .iter()
                                .filter(|binder| binder.name == parameter.name.name)
                                .map(|binder| binder.semantic_type.clone())
                                .collect(),
                        ),
                        fsl_forms::ActivationForm::Origin => None,
                    };
                }
                (
                    form.name.name.clone(),
                    refinement::ImportedProtocolClasses {
                        classes,
                        model_selections: checked
                            .roles
                            .iter()
                            .filter_map(|role| role.model_selection.clone())
                            .collect(),
                        object_types: checked
                            .roles
                            .iter()
                            .filter_map(|role| role.context.clone())
                            .collect(),
                    },
                )
            })
            .collect();
        let mut dependency_references = Vec::new();
        for pending in contract_diagnostics.take_dependency_references() {
            let referring_declaration = match &pending.site.origin {
                Origin::Body { function, .. } | Origin::Measure { function, .. } => {
                    function.clone()
                }
                Origin::StateClause { clause, .. } => clause.clone(),
                Origin::TypeDeclaration { name } => {
                    if let Some(index) = temporal_declaration_index(name) {
                        let Some(temporal) = temporal_clauses.get(index) else {
                            continue;
                        };
                        temporal.clause().name().to_owned()
                    } else {
                        name.clone()
                    }
                }
                Origin::ProtocolAttempt { protocol, .. } => {
                    let Some(protocol) = self_protocols.get(*protocol) else {
                        continue;
                    };
                    protocol.name.name.clone()
                }
                Origin::ModelOperationClause { operation, .. } => operation.clone(),
                Origin::Expression => continue,
            };
            let Some(source_region) = regions.region(&pending.site) else {
                // A compiler-synthesized expression has no authored source
                // occurrence and therefore is not a static reference row.
                continue;
            };
            let source = source_region.source().clone();
            let (target, library) = match pending.target {
                PendingDependencyTarget::LocalFunction(index) => (
                    functions
                        .get(index)
                        .map(|(_, function)| function.identity.clone()),
                    None,
                ),
                PendingDependencyTarget::Imported { library, target } => {
                    (Some(target), Some(library))
                }
            };
            let Some(target) = target else {
                continue;
            };
            dependency_references.push(CheckedDependencyReference {
                source,
                referring_declaration,
                kind: CheckedDependencyKind::PredicateCall,
                site: CheckedDependencySite::Expression(pending.site),
                name: pending.name,
                target,
                library,
            });
        }
        for (source_index, form) in self_protocols.iter().enumerate() {
            let Some(checked_index) = protocol_places.get(source_index).copied().flatten() else {
                continue;
            };
            let Some(checked) = checked_protocols.get(checked_index) else {
                continue;
            };
            let source_owner = self_source_owners
                .get(&form.name.name)
                .unwrap_or(&source)
                .clone();
            for attempt in &form.attempts {
                let Some(checked_attempt) = checked
                    .attempts
                    .iter()
                    .find(|entry| entry.declaration == attempt.declaration)
                else {
                    continue;
                };
                for (contract, target) in attempt.contracts.iter().zip(&checked_attempt.contracts) {
                    dependency_references.push(CheckedDependencyReference {
                        source: source_owner.clone(),
                        referring_declaration: form.name.name.clone(),
                        kind: CheckedDependencyKind::OperationContract,
                        site: CheckedDependencySite::OperationContract(contract.span),
                        name: contract.name.clone(),
                        target: target.clone(),
                        library: None,
                    });
                }
            }
            for requirement in &form.requirements {
                let target = checked.requirements.iter().find_map(|bound| {
                    temporal_clauses
                        .get(bound.temporal)
                        .filter(|temporal| temporal.clause().name() == requirement.temporal.name)
                        .map(TemporalClauseNode::identity)
                });
                if let Some(target) = target {
                    dependency_references.push(CheckedDependencyReference {
                        source: source_owner.clone(),
                        referring_declaration: form.name.name.clone(),
                        kind: CheckedDependencyKind::TemporalObligation,
                        site: CheckedDependencySite::TemporalRequirement(requirement.temporal.span),
                        name: requirement.temporal.name.clone(),
                        target,
                        library: None,
                    });
                }
            }
        }
        dependency_references.sort_by(|left, right| {
            let source_span = |reference: &CheckedDependencyReference| match &reference.site {
                CheckedDependencySite::Expression(location) => regions
                    .region(location)
                    .map_or((u64::MAX, u64::MAX), |region| {
                        (region.start(), region.end())
                    }),
                CheckedDependencySite::OperationContract(span)
                | CheckedDependencySite::TemporalRequirement(span) => (
                    u64::try_from(span.start).unwrap_or(u64::MAX),
                    u64::try_from(span.end).unwrap_or(u64::MAX),
                ),
            };
            left.source
                .cmp(&right.source)
                .then_with(|| source_span(left).cmp(&source_span(right)))
                .then_with(|| left.referring_declaration.cmp(&right.referring_declaration))
                .then_with(|| left.kind.cmp(&right.kind))
                .then_with(|| left.name.cmp(&right.name))
                .then_with(|| left.target.cmp(&right.target))
        });
        dependency_references.dedup();
        if !protocol_check_refusals.is_empty() || !unit_refusals.is_empty() {
            // A continuation graph may retain clean siblings beside a
            // refusal. It must not publish a partial package reference set.
            dependency_references.clear();
        }
        // FSL FR-246-AC-4: one `schedulability` requirement record per
        // checked task-set claim, keyed by the claim's `claim` occurrence. A
        // claim of a refused task set has no node and writes none.
        for claim in checked_task_sets.claims() {
            let Some(occurrence) = claim.occurrence() else {
                continue;
            };
            let unkeyable = || {
                vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]
            };
            let boolean = builtin_boolean_type_key(&package_name).map_err(|_| unkeyable())?;
            let mut claim_requirements = claim.requirements();
            if matches!(&claim.claim, ScheduleClaim::Schedulable(_))
                && checked_task_sets
                    .releases()
                    .iter()
                    .any(|release| release.task_set() == claim.task_set)
            {
                claim_requirements = claim_requirements.for_task_product();
            }
            let record =
                claims::RequirementRecord::model_claim(claim_requirements, claims::wire(boolean));
            match requirements.entry(occurrence) {
                std::collections::hash_map::Entry::Vacant(slot) => {
                    slot.insert(record);
                }
                std::collections::hash_map::Entry::Occupied(_) => return Err(unkeyable()),
            }
        }
        let verification_plan_domain_keys = self_verification_plans
            .iter()
            .map(|plan| {
                // FR-480-AC-21: a domain `N::T` is the `T` of the package the
                // plan's own unit binds `N` to.
                let unit = self_source_owners.get(&plan.name.name);
                plan.steps
                    .iter()
                    .map(|step| {
                        let (alias, object) = step
                            .domain
                            .name
                            .split_once("::")
                            .unwrap_or(("", step.domain.name.as_str()));
                        let object = Identifier::new(object.to_owned()).ok()?;
                        let package = scope.model_spellings().package_identity(unit, alias);
                        model_objects
                            .read(alias, package)
                            .and_then(|objects| objects.get(&object))
                            .cloned()
                            .or_else(|| {
                                self_unit_alias_names
                                    .iter()
                                    .any(|name| name == &step.domain.name)
                                    .then(|| filament_checked::key::DeclarationKey {
                                        package: package_name.clone(),
                                        node: step.domain.name.clone(),
                                    })
                            })
                    })
                    .collect()
            })
            .collect();
        let source_clock_members: BTreeMap<filament_exact::NodeKey, SourceClockMembers> = models
            .iter()
            .flat_map(AdmittedModel::source_clock_members)
            .map(|(key, members)| (key.clone(), members.clone()))
            .collect();
        let evaluator_scope = scope.evaluator_view();
        let evaluator_dispatch_tables = evaluator_dispatch_tables(&dispatch_tables);
        let evaluator_task_sets = crate::evaluator::task_sets(&checked_task_sets);
        let evaluator_probabilistic = crate::evaluator::probabilistic_model(&probabilistic_model);
        let assurance_profile_selected = self_profile_selections.iter().any(|profile| {
            profile::AssuranceProfile::from_identity(&profile.selection.identity).is_some()
        });
        let mut graph = FslCheckedGraph {
            graph_identity: CheckedGraphIdentity::fresh(),
            source,
            profile_selections: self_profile_selections,
            sources: self_sources,
            source_owners: self_source_owners,
            function_sources: self_function_sources,
            package_name,
            scope,
            evaluator_scope,
            evaluation_units,
            functions: std::sync::Arc::new(functions),
            evaluator_functions,
            dispatch_tables,
            evaluator_dispatch_tables,
            occurrences,
            occurrences_by_location: OccurrencesByLocation::default(),
            parameter_spans,
            requirements: requirements.into(),
            model_correspondence,
            // A later entry for a key replaces an earlier one, as an insert
            // would: the ranking is stable and collecting keeps the last.
            type_nodes: key_order::sorted_by_key(type_nodes, |(node, _)| node)
                .into_iter()
                .collect(),
            function_check_modes,
            semantic_graph,
            checked_node_keys: std::sync::Arc::new(checked_node_keys),
            use_captures: std::sync::Arc::new(use_captures),
            dependency_references,
            equality_producer_data,
            equality_producer_identities,
            dispatch_producer_decisions,
            effective_limits: limits,
            form_spans,
            type_spans,
            site_spans,
            synthesized_spans,
            clause_declaration_spans,
            embedding,
            model_selections,
            selected_views: self_selected_views,
            selected_exact_identity_rows: self_selected_exact_identity_rows,
            selected_tuple_declaration_rows: self_selected_tuple_declaration_rows,
            operation_effects,
            operation_bodies,
            protocol_population_types,
            model_roots,
            model_root_locations,
            header_layers,
            assurance_profile_selected,
            source_packages,
            source_object_identity_fields,
            extension_selections,
            extension_definitions,
            time_sources: self_time_sources,
            time_units: time_units.clone(),
            state_clauses: std::sync::Arc::new(state_clauses),
            operation_clauses: std::sync::Arc::new(operation_clauses),
            type_invariants: std::sync::Arc::new(type_invariants),
            evaluator_type_invariants: std::sync::Arc::new(evaluator_type_invariants),
            terminals: std::sync::Arc::new(terminals),
            timed_models: std::sync::Arc::new(timed_models),
            source_clock_members,
            source_parameter_nodes,
            clock_declaration_table: Default::default(),
            refinements: std::sync::Arc::new(refinements),
            abstractions: self_abstractions,
            guarantee_forms: self_guarantees,
            guarantees: Vec::new(),
            composition_forms: self_compositions,
            compositions: Vec::new(),
            verification_plans: self_verification_plans,
            verification_plan_domain_keys,
            temporal_subject_aliases,
            predicate_names,
            model_names,
            protocol_classes,
            protocols: checked_protocols,
            protocol_order: self_protocols
                .iter()
                .map(|protocol| protocol.name.name.clone())
                .collect(),
            protocol_refusals: std::mem::take(protocol_check_refusals),
            unit_refusals,
            unit_refusal_region: None,
            protocol_node_keys: lowered_protocol_members
                .into_iter()
                .map(|(name, members)| {
                    (
                        name,
                        CheckedProtocolNodeKeys {
                            clause: Some(members.clause),
                            nodes: members.nodes,
                            channels: members.channels,
                            roles: members.roles,
                            compensations: members.compensations,
                            terminal: members.terminal,
                            binders: members.binders,
                            expressions: members.expressions,
                        },
                    )
                })
                .collect(),
            temporal_clauses,
            hyper_nodes,
            finite_hyper_nodes,
            step_relations: Vec::new(),
            step_relation_lowerings: Vec::new(),
            state_graph_claims: std::sync::Arc::new(state_graph_nodes),
            synthesis_claims: checked_syntheses
                .iter()
                .zip(&lowered_syntheses)
                .map(|(checked, node)| {
                    CheckedSynthesisClaim::new(
                        node.clone(),
                        checked.form.name.name.clone(),
                        checked.form.span,
                    )
                })
                .collect(),
            syntheses: checked_syntheses.clone(),
            hybrid_syntheses: checked_hybrid_syntheses,
            hybrid_models: checked_hybrid_models,
            hybrid_claims: checked_hybrid_claim_list,
            hybrid_claim_sites,
            probabilistic: std::sync::Arc::new(probabilistic_model),
            evaluator_probabilistic,
            task_sets: checked_task_sets,
            evaluator_task_sets,
            operation_frames,
            model_objects,
            model_owners,
            model_non_owners,
            owner_types,
            object_types,
            object_nodes,
            model_populations,
            population_bounds,
            population_keys,
            declaration_keys,
            attempt_spans: regions.attempt_spans,
            abstraction: None,
        };
        graph.check_clock_declaration_table()?;
        // FR-304: the unit's `abstraction` declarations check to the one
        // relation the package carries.
        match graph.check_declared_abstraction() {
            Ok(relation) => graph.abstraction = relation,
            Err(found) => {
                return Err(found
                    .into_iter()
                    .map(|(index, refusal)| SemanticCheckRefusal {
                        location: graph.abstraction_location(index),
                        cause: Box::new(CheckCause::Abstraction(Box::new(refusal))),
                    })
                    .collect());
            }
        }
        // FSpec FR-490: the unit's `guarantee` declarations check against the
        // relation and the temporal clauses.
        match graph.derive_guarantees() {
            Ok(()) => {}
            Err(found) => {
                return Err(found
                    .into_iter()
                    .map(|(index, refusal)| SemanticCheckRefusal {
                        location: graph.guarantee_location(index),
                        cause: Box::new(CheckCause::Abstraction(Box::new(
                            AbstractionRefusal::Guarantee(Box::new(refusal)),
                        ))),
                    })
                    .collect());
            }
        }
        // FSpec FR-491: the unit's `compose` declarations check against the
        // imported component packages.
        match graph.check_declared_compositions() {
            Ok(compositions) => graph.compositions = compositions,
            Err(found) => {
                return Err(found
                    .into_iter()
                    .map(|(index, refusal)| SemanticCheckRefusal {
                        location: graph.composition_location(index),
                        cause: Box::new(CheckCause::Abstraction(Box::new(
                            AbstractionRefusal::Composition(Box::new(refusal)),
                        ))),
                    })
                    .collect());
            }
        }
        graph.step_relation_lowerings = lowered_relations;
        let lowered_relations = graph.step_relation_lowerings.clone();
        finish_step_relations(&mut graph, checked_relations, lowered_relations)?;
        // FSpec FR-746 admits no empty checked graph. A type alias is a
        // name for another node and does not itself populate the wire graph,
        // so refuse it here at S3 rather than letting E4 report an empty
        // projection later. Type declarations are kept separately from the
        // expression semantic graph, which is why both inventories are
        // checked.
        if graph.semantic_graph.nodes().next().is_none()
            && graph.type_nodes.is_empty()
            && graph.model_roots.is_empty()
        {
            return Err(vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::EmptyPackage {
                    package_name: graph.package_name.clone(),
                    sources: graph.sources.clone(),
                }),
            }]);
        }
        // Every occurrence is recorded by now.
        graph.occurrences_by_location = occurrences_by_location(&graph.occurrences);
        reward_validation::check_reward_signs(
            &graph,
            reward_evaluator,
            &mut contract_meter,
            limits.work_budget(),
        )?;
        Ok(graph)
    }
}

impl FslCheckedGraph {
    /// Derive each `guarantee` declaration's facts against the relation the
    /// graph holds.
    fn derive_guarantees(&mut self) -> Result<(), Vec<(usize, guarantee::GuaranteeRefusal)>> {
        self.guarantees = self.check_declared_guarantees()?;
        Ok(())
    }

    /// Check `bindings` against `shared` ([`Self::check_abstraction`]) and
    /// make the relation they give, declared at `sites`, its
    /// abstraction relation: everything checking derives from the relation
    /// (each guarantee's item refusal and relation node, each step
    /// relation's claim node, occurrences and requirement records) is derived
    /// again, by the functions checking uses. The relation is only ever one
    /// checked against this graph, and no new graph is handed out (FR-087
    /// R-10). The graph is copied once: the copy replaces `shared`, so
    /// another holder of the earlier graph keeps it unchanged.
    ///
    /// # Errors
    ///
    /// Every refusal of the bindings, or an [`AbstractionRefusal`] when a
    /// derivation refuses; a refusal leaves `shared` as it was.
    #[implements("FR-306-AC-5")]
    pub fn bind_abstraction(
        shared: &mut std::sync::Arc<Self>,
        bindings: &[AuthoredBinding],
        sites: Vec<Location>,
    ) -> Result<(), Vec<AbstractionRefusal>> {
        let relation = shared.check_abstraction(bindings)?.with_sites(sites);
        let mut graph = Self::clone(shared);
        graph.abstraction = Some(relation);
        graph.derive_guarantees().map_err(|found| {
            found
                .into_iter()
                .map(|(_, refusal)| AbstractionRefusal::Guarantee(Box::new(refusal)))
                .collect::<Vec<_>>()
        })?;
        let relations = graph.retract_step_relations();
        let lowered_relations = graph.step_relation_lowerings.clone();
        finish_step_relations(&mut graph, relations, lowered_relations).map_err(|found| {
            found
                .into_iter()
                .map(|refusal| match *refusal.cause {
                    CheckCause::Abstraction(cause) => *cause,
                    // Every other refusal of the derivation is an invariant.
                    _ => AbstractionRefusal::Internal(
                        filament_semantic_value::catalog::InternalFault::new(
                            "check.abstraction",
                            "step-relations-derive-for-a-bound-relation",
                        ),
                    ),
                })
                .collect::<Vec<_>>()
        })?;
        graph.occurrences_by_location = occurrences_by_location(&graph.occurrences);
        *shared = std::sync::Arc::new(graph);
        Ok(())
    }

    /// Take out what [`finish_step_relations`] added for each step relation,
    /// and give the relations back to be finished again.
    fn retract_step_relations(&mut self) -> Vec<hyper_clause::CheckedModelRelation> {
        let relations = std::mem::take(&mut self.step_relations);
        let mut claims = std::collections::HashSet::new();
        for relation in &relations {
            if let Some(key) = relation.identity() {
                self.semantic_graph.remove_finalized(&key);
                self.occurrences
                    .retract_last(&key, family::OccurrenceRole::Declaration);
                self.occurrences
                    .retract_last(&key, family::OccurrenceRole::Claim);
            }
            claims.extend(relation.occurrence().cloned());
        }
        self.requirements = std::mem::take(&mut self.requirements).without(&claims);
        relations
    }
}

/// QSL-552: finalize FR-180 claims after the checked abstraction relation is
/// known, because the implementation reference participates in claim
/// identity and the abstraction node is keyed from the assembled graph.
#[implements("FR-306-AC-6")]
fn finish_step_relations(
    graph: &mut FslCheckedGraph,
    checked: Vec<hyper_clause::CheckedModelRelation>,
    lowered: Vec<lowering::LoweredStepRelation>,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    if checked.len() != lowered.len() {
        return Err(vec![SemanticCheckRefusal {
            location: root(Origin::Expression),
            cause: Box::new(CheckCause::InternalFault(Box::new(
                KeyFault::UnkeyableRequirements,
            ))),
        }]);
    }
    let mut relations = Vec::with_capacity(checked.len());
    // The relations' records, ranked into the package's once at the end.
    // One occurrence may hold distinct capability records (FR-477).
    let mut added = Vec::new();
    for (index, (relation, lowered)) in checked.into_iter().zip(lowered).enumerate() {
        let location = hyper_clause::lowering::hyper_location(
            index,
            hyper_clause::lowering::Site::Relation(index),
        );
        let abstraction = graph.abstraction.as_ref();
        let has_bound_frame = relation.executions().iter().any(|(_, operation)| {
            abstraction.is_some_and(|relation| {
                relation
                    .get(&AbstractionKey::Frame(operation.clone()))
                    .is_some()
            })
        });
        let abstraction_node = if has_bound_frame {
            let relation = abstraction.ok_or_else(|| {
                vec![SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "S4",
                            "bound-step-relation-has-abstraction",
                        ),
                    )))),
                }]
            })?;
            Some(
                graph
                    .abstraction_nodes(relation)
                    .map_err(|reason| {
                        vec![SemanticCheckRefusal {
                            location: location.clone(),
                            cause: Box::new(CheckCause::Abstraction(Box::new(
                                AbstractionRefusal::of_nodes(reason),
                            ))),
                        }]
                    })?
                    .relation()
                    .key(),
            )
        } else {
            None
        };
        let boolean = lowered.boolean.clone();
        let (node, code_roots) = lowering::finish_step_relation(
            lowered,
            &relation,
            abstraction,
            abstraction_node,
            graph.package_name(),
        )
        .map_err(|refusal| vec![refusal])?;
        let key = node.key();
        graph.semantic_graph.insert_finalized(node).map_err(|_| {
            vec![SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]
        })?;
        graph.occurrences.record(
            key.clone(),
            family::OccurrenceRole::Declaration,
            location.clone(),
        );
        let claim_origin =
            graph
                .occurrences
                .record(key.clone(), family::OccurrenceRole::Claim, location.clone());
        let occurrence = OccurrenceKey::new(claims::wire(key.clone()), claim_origin);
        let requirements = relation
            .model_claim()
            .requirements(claims::wire(key.clone()), &[], &[], &[])
            .map_err(|_| {
                vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]
            })?;
        let record =
            claims::RequirementRecord::model_claim(requirements, claims::wire(boolean.clone()));
        added.push((occurrence.clone(), record));
        if let Some(code_claim) =
            abstraction.and_then(|abstraction| relation.code_claim(abstraction))
        {
            let roots: Vec<_> = code_roots.iter().cloned().map(claims::wire).collect();
            let code_requirements = code_claim.requirements(&roots).map_err(|_| {
                vec![SemanticCheckRefusal {
                    location: root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(
                        KeyFault::UnkeyableRequirements,
                    ))),
                }]
            })?;
            let code_record = claims::RequirementRecord::unguarded(
                code_requirements,
                ValueType::Boolean,
                claims::wire(boolean),
                references::ModelReferences::default(),
            );
            added.push((occurrence.clone(), code_record));
        }
        relations.push(relation.assembled_at(key, occurrence));
    }
    graph.step_relations = relations;
    graph.requirements = std::mem::take(&mut graph.requirements)
        .extended(added)
        .map_err(|_| {
            vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]
        })?;
    Ok(())
}

/// `found` with the refusals a protocol subject kept for its clause's check.
/// Add the function calls written in a temporal model-context claim. A helper
/// is typed through the StateModel family only when one of these calls (or a
/// transitive helper call) reaches it.
fn add_temporal_model_calls(form: &fsl_forms::TemporalClauseForm, calls: &mut Vec<String>) {
    add_activation_model_calls(&form.activation, calls);
    for capture in &form.captures {
        calls.extend(layer::called_functions(&capture.value.expression));
    }
    add_temporal_formula_model_calls(&form.formula, calls);
}

fn add_activation_model_calls(activation: &fsl_forms::ActivationForm, calls: &mut Vec<String>) {
    if let fsl_forms::ActivationForm::Each {
        when: Some(when), ..
    } = activation
    {
        calls.extend(layer::called_functions(&when.expression));
    }
}

fn add_temporal_formula_model_calls(
    formula: &fsl_forms::TemporalFormulaForm,
    calls: &mut Vec<String>,
) {
    for (_, node) in formula.iter() {
        if let fsl_forms::TemporalNodeForm::Holds { condition, .. } = node {
            calls.extend(layer::called_functions(&condition.expression));
        }
    }
}

fn add_measure_model_calls(measure: &fsl_forms::MeasureForm, calls: &mut Vec<String>) {
    match measure {
        fsl_forms::MeasureForm::Accumulate { window, .. }
        | fsl_forms::MeasureForm::Steps { window, .. }
        | fsl_forms::MeasureForm::Elapsed { window, .. } => {
            calls.extend(layer::called_functions(&window.from.expression));
            calls.extend(layer::called_functions(&window.until.expression));
        }
        fsl_forms::MeasureForm::Fraction(fraction) => {
            calls.extend(layer::called_functions(&fraction.predicate.expression));
        }
    }
}

fn add_probabilistic_body_model_calls(
    body: &fsl_forms::ProbabilisticBody,
    calls: &mut Vec<String>,
) {
    match body {
        fsl_forms::ProbabilisticBody::Probability { event, .. } => match event {
            fsl_forms::EventForm::Temporal(formula) => {
                add_temporal_formula_model_calls(formula, calls);
            }
            fsl_forms::EventForm::Compare {
                measure, threshold, ..
            } => {
                add_measure_model_calls(measure, calls);
                calls.extend(layer::called_functions(&threshold.expression));
            }
        },
        fsl_forms::ProbabilisticBody::Quantile {
            measure, threshold, ..
        } => {
            add_measure_model_calls(measure, calls);
            calls.extend(layer::called_functions(&threshold.expression));
        }
        fsl_forms::ProbabilisticBody::MeanOfFraction { fraction, .. } => {
            calls.extend(layer::called_functions(&fraction.predicate.expression));
        }
        fsl_forms::ProbabilisticBody::LongRunFraction { predicate, .. } => {
            calls.extend(layer::called_functions(&predicate.expression))
        }
        fsl_forms::ProbabilisticBody::ExpectedUntil {
            target, threshold, ..
        } => {
            calls.extend(layer::called_functions(&target.expression));
            calls.extend(layer::called_functions(&threshold.expression));
        }
    }
}

fn with_deferred(
    mut found: Vec<SemanticCheckRefusal>,
    deferred: &[SemanticCheckRefusal],
) -> Vec<SemanticCheckRefusal> {
    found.extend_from_slice(deferred);
    found
}

/// Each `model` alias's object types by artifact id (the `T` of
/// `ix://<package>/T`), and every object type's effective identity by
/// declaration key: the tables field selection and population keys read.
fn model_object_tables(models: &[AdmittedModel]) -> (ModelTypeTable, TypeIdentities) {
    type_tables(models, |model| Box::new(model.object_types()))
}

/// FR-115, FR-121: the same tables over every operation owner (an object
/// type, a process or a state machine): the tables
/// [`FslCheckedGraph::resolve_operation`] and [`FslCheckedGraph::operation_frame`]
/// read. The artifact id is derived once here, so a selection resolves by
/// map lookup.
fn model_owner_tables(models: &[AdmittedModel]) -> (ModelTypeTable, TypeIdentities) {
    type_tables(models, |model| Box::new(model.operation_owners()))
}

pub(crate) type ModelTypeTable =
    PackageTable<BTreeMap<Identifier, filament_checked::key::DeclarationKey>>;
type TypeIdentities = BTreeMap<filament_checked::key::DeclarationKey, filament_exact::EffectiveId>;

/// The tables of the declarations `select` picks from each admitted model.
fn type_tables<'m>(
    models: &'m [AdmittedModel],
    select: impl Fn(
        &'m AdmittedModel,
    ) -> Box<
        dyn Iterator<
                Item = (
                    &'m filament_checked::key::DeclarationKey,
                    filament_exact::EffectiveId,
                ),
            > + 'm,
    >,
) -> (ModelTypeTable, TypeIdentities) {
    let mut by_alias = ModelTypeTable::default();
    let mut identities = BTreeMap::new();
    for model in models {
        let mut objects = BTreeMap::new();
        for (key, id) in select(model) {
            identities.insert(key.clone(), id);
            if let Some(artifact) =
                crate::model::intake::type_identity_segment(&key.package, &key.node)
                    .and_then(|artifact| Identifier::new(artifact).ok())
            {
                objects.insert(artifact, key.clone());
            }
        }
        // The source models of a package's several units each carry their own
        // identity but are one model under one alias (FR-569), so the table
        // joins their declarations under one key instead of the last unit's
        // replacing the rest. Two units may bind one alias to two packages
        // (FR-480-AC-20): each package keeps its own declarations.
        if let Some(alias) = model.alias() {
            by_alias
                .entry(alias, &model.selection().identity)
                .extend(objects);
        }
    }
    (by_alias, identities)
}

/// FR-116, FR-121: each `model` alias's top-level declarations that are not
/// operation owners, by artifact id.
fn model_non_owner_tables(
    models: &[AdmittedModel],
) -> PackageTable<std::collections::BTreeSet<Identifier>> {
    let mut table: PackageTable<std::collections::BTreeSet<Identifier>> = PackageTable::default();
    for model in models {
        let Some(alias) = model.alias() else {
            continue;
        };
        let names = model.non_owner_declarations().filter_map(|key| {
            crate::model::intake::type_identity_segment(&key.package, &key.node)
                .and_then(|artifact| Identifier::new(artifact).ok())
        });
        table
            .entry(alias, &model.selection().identity)
            .extend(names);
    }
    table
}

/// ADR-012 §15.7: each `model` alias's population declarations by artifact
/// id (the `P` of `ix://<package>/P`), each with the canonical member type
/// and ordinal [`AdmittedModel::population_domains`] gives it -- the same
/// iterator a requirement record's population domain comes from.
fn model_population_tables(
    models: &[AdmittedModel],
) -> PackageTable<BTreeMap<Identifier, state_clause::PopulationDomain>> {
    let mut table: PackageTable<BTreeMap<Identifier, state_clause::PopulationDomain>> =
        PackageTable::default();
    for model in models {
        let Some(alias) = model.alias() else {
            continue;
        };
        let populations = model
            .population_domains()
            .filter_map(|(ordinal, population, object)| {
                let artifact = crate::model::intake::type_identity_segment(
                    &population.key.package,
                    &population.key.node,
                )
                .and_then(|artifact| Identifier::new(artifact).ok())?;
                let maximum = model
                    .population_bound(&population.key)
                    .map(|bound| bound.maximum);
                Some((
                    artifact,
                    state_clause::PopulationDomain {
                        object,
                        ordinal,
                        maximum,
                    },
                ))
            });
        table
            .entry(alias, &model.selection().identity)
            .extend(populations);
    }
    table
}

/// One `bound` declaration as checked (FR-380): the population it bounds
/// and its authored maximum. The bound is part of the population's meaning
/// (ADR-014 B-1), never a resource limit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedPopulationBound {
    /// The declared label.
    pub label: String,
    /// The alias of the `model` declaration whose population it bounds.
    pub model: String,
    /// The population's artifact id, the `P` of `M::P`.
    pub population: Identifier,
    /// The inclusive maximum object count `N`.
    pub maximum: u64,
}

/// Build the FSpec FR-322 operation-effect projection from the exact
/// admitted declaration records. Any missing source identity makes the whole
/// optional carrier unavailable; partial rows are never retained.
fn checked_model_operation_effects(
    models: &[AdmittedModel],
    source: &fsl_foundation::source::provenance::RawSourceRef,
) -> Option<Vec<filament_contract_model::CheckedOperationEffectRow>> {
    use filament_contract_model::{
        CheckedFieldScope, CheckedFrameModification, CheckedOperationEffect,
        CheckedOperationEffectOrigin, CheckedOperationEffectProvenance, CheckedOperationEffectRow,
        CheckedScopedDeletion,
    };

    if models.is_empty() {
        return None;
    }
    let ids = crate::check::wire_id::StructuralIds::default();
    let mut rows = Vec::new();
    let mut seen_documents = BTreeSet::new();
    for model in models {
        if !seen_documents.insert(model.selected_document()) {
            continue;
        }
        let document = model.source_identity().unwrap_or_else(|| {
            if model.source_package().is_some() {
                source.identity()
            } else {
                model.selected_document()
            }
        });
        for (_owner_record, operation) in model.operation_effect_inputs() {
            let declaring_key = model.model_node_key(&operation.owner)?;
            let declaring = ids.id(&declaring_key);
            let operation_name = model.original_member_name(&operation.key)?.to_owned();
            let source_declaration = model.source_package().is_some();
            let provenance_member = if source_declaration {
                let object_name = crate::model::intake::type_identity_segment(
                    &operation.owner.package,
                    &operation.owner.node,
                )?;
                format!("{object_name}::{operation_name}").into_boxed_str()
            } else {
                operation.key.node.as_str().into()
            };
            let mut modifies = Vec::new();
            for member in &operation.effect.modifies {
                let record = model.declaration_record(member)?;
                match record {
                    crate::model::domain_package::DomainPackageRecord::Relationship(_) => {
                        let declaration = model.model_node_key(member)?;
                        modifies.push(CheckedFrameModification::Relationship {
                            declaration: ids.id(&declaration),
                        });
                    }
                    crate::model::domain_package::DomainPackageRecord::FieldMember(field) => {
                        let name = model.original_member_name(member)?.to_owned();
                        let declaration = model.model_node_key(&field.owner)?;
                        modifies.push(CheckedFrameModification::Field {
                            declaration: ids.id(&declaration),
                            name: name.into(),
                            scope: CheckedFieldScope::EveryObject,
                        });
                    }
                    _ => return None,
                }
            }
            for member in &operation.effect.receiver_modifies {
                let crate::model::domain_package::DomainPackageRecord::FieldMember(field) =
                    model.declaration_record(member)?
                else {
                    return None;
                };
                let name = model.original_member_name(member)?.to_owned();
                let declaration = model.model_node_key(&field.owner)?;
                modifies.push(CheckedFrameModification::Field {
                    declaration: ids.id(&declaration),
                    name: name.into(),
                    scope: CheckedFieldScope::Receiver,
                });
            }
            modifies.sort_by(|left, right| {
                effect_modification_key(left).cmp(&effect_modification_key(right))
            });
            let mut creates = operation
                .effect
                .creates
                .iter()
                .map(|declaration| model.model_node_key(declaration).map(|key| ids.id(&key)))
                .collect::<Option<Vec<_>>>()?;
            creates.sort();
            let mut deletes = operation
                .effect
                .deletes
                .iter()
                .map(|declaration| model.model_node_key(declaration).map(|key| ids.id(&key)))
                .collect::<Option<Vec<_>>>()?;
            deletes.sort();
            let mut deletes_scoped = Vec::new();
            if operation.effect.deletes_receiver {
                deletes_scoped.push(CheckedScopedDeletion::Receiver);
            }
            let mut parameters = operation.effect.deletes_arguments.clone();
            parameters.sort();
            deletes_scoped.extend(
                parameters
                    .into_iter()
                    .map(|name| CheckedScopedDeletion::Parameter { name: name.into() }),
            );
            let row = CheckedOperationEffectRow {
                document: document.into(),
                declaring,
                operation: operation_name.into(),
                effect: CheckedOperationEffect {
                    modifies,
                    creates,
                    deletes,
                    deletes_scoped,
                },
                provenance: CheckedOperationEffectProvenance {
                    origin: if source_declaration {
                        CheckedOperationEffectOrigin::SourceDeclarationOperationFrame
                    } else {
                        CheckedOperationEffectOrigin::ModelDocumentOperationFrame
                    },
                    member: provenance_member,
                },
            };
            rows.push(row);
        }
    }
    // FSpec FR-322 and FR-496: `document` as UTF-8 bytes, then `declaring` by
    // structural identity, then `operation` as UTF-8 bytes. The declaring
    // `DeclarationKey` order is not that order: the structural path leads
    // with the declaration's form.
    rows.sort_by(|left, right| {
        left.document
            .as_bytes()
            .cmp(right.document.as_bytes())
            .then_with(|| left.declaring.cmp(&right.declaring))
            .then_with(|| left.operation.as_bytes().cmp(right.operation.as_bytes()))
    });
    (!rows.is_empty()).then_some(rows)
}

/// One FR-576 `operation_bodies` row before its node is emitted: the
/// FR-496 key of an operation member and its body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedOperationBody {
    /// The selected document, as in FR-496.
    pub document: String,
    /// The structural id of the declaring node, as in FR-496.
    pub declaring: filament_contract_model::CheckedNodeId,
    /// The original member name, as in FR-496.
    pub operation: String,
    /// The index of the operation's body clause function, or `None` for an
    /// operation without an authored body.
    pub body: Option<usize>,
}

/// FR-576: the body of every operation FR-496 emits a row for, on the same
/// key and in the same order. A body is the function `check` built for the
/// operation's `DeclarationKey`. `check` builds that function for every
/// operation with a body or refuses the compile (FR-576-AC-10 for a body
/// with no declared result), so an operation with `has_body` and no function
/// is unreachable here; it makes the whole member unavailable rather than
/// emit a partial one.
fn checked_model_operation_bodies(
    models: &[AdmittedModel],
    model_clauses: &BTreeMap<usize, ModelClause>,
    source: &fsl_foundation::source::provenance::RawSourceRef,
) -> Option<Vec<CheckedOperationBody>> {
    if models.is_empty() {
        return None;
    }
    let mut body_of: BTreeMap<&filament_checked::key::DeclarationKey, usize> = BTreeMap::new();
    for (&index, clause) in model_clauses {
        if clause.kind == fsl_forms::DeclaredClauseKind::Body {
            body_of.entry(&clause.declaration).or_insert(index);
        }
    }
    let ids = crate::check::wire_id::StructuralIds::default();
    let mut rows = Vec::new();
    let mut seen_documents = BTreeSet::new();
    for model in models {
        if !seen_documents.insert(model.selected_document()) {
            continue;
        }
        for (_owner, operation) in model.operation_effect_inputs() {
            let declaring = ids.id(&model.model_node_key(&operation.owner)?);
            let body = body_of.get(&operation.key).copied();
            if body.is_none() && operation.has_body {
                return None;
            }
            rows.push(CheckedOperationBody {
                document: model
                    .source_identity()
                    .unwrap_or_else(|| {
                        if model.source_package().is_some() {
                            source.identity()
                        } else {
                            model.selected_document()
                        }
                    })
                    .into(),
                declaring,
                operation: model.original_member_name(&operation.key)?.to_owned(),
                body,
            });
        }
    }
    rows.sort_by(|left, right| {
        left.document
            .as_bytes()
            .cmp(right.document.as_bytes())
            .then_with(|| left.declaring.cmp(&right.declaring))
            .then_with(|| left.operation.as_bytes().cmp(right.operation.as_bytes()))
    });
    (!rows.is_empty()).then_some(rows)
}

fn effect_modification_key(
    entry: &filament_contract_model::CheckedFrameModification,
) -> (&filament_contract_model::CheckedNodeId, &str, u8) {
    use filament_contract_model::{CheckedFieldScope, CheckedFrameModification};
    match entry {
        CheckedFrameModification::Relationship { declaration } => (declaration, "", 0),
        CheckedFrameModification::Field {
            declaration,
            name,
            scope,
        } => (
            declaration,
            name.as_ref(),
            match scope {
                CheckedFieldScope::EveryObject => 0,
                CheckedFieldScope::Receiver => 1,
            },
        ),
    }
}

/// FR-380: each `bound` declaration the admitted models hold, ascending by
/// label (a label names one bound, so the order depends on no declaration
/// order).
fn checked_population_bounds(models: &[AdmittedModel]) -> Vec<CheckedPopulationBound> {
    let mut bounds: Vec<CheckedPopulationBound> = models
        .iter()
        .flat_map(|model| {
            model.population_bounds().filter_map(|bound| {
                let population = crate::model::intake::type_identity_segment(
                    &bound.population.package,
                    &bound.population.node,
                )
                .and_then(|artifact| Identifier::new(artifact).ok())?;
                Some(CheckedPopulationBound {
                    label: bound.label.clone(),
                    model: model.alias()?.to_owned(),
                    population,
                    maximum: bound.maximum,
                })
            })
        })
        .collect();
    bounds.sort_by(|left, right| left.label.cmp(&right.label));
    bounds
}

/// FR-304: each admitted population's declaration key, with the population
/// domain [`AdmittedModel::population_domains`] gives it.
fn population_key_table(
    models: &[AdmittedModel],
) -> BTreeMap<filament_checked::key::DeclarationKey, state_clause::PopulationDomain> {
    models
        .iter()
        .flat_map(|model| {
            model
                .population_domains()
                .map(|(ordinal, population, object)| {
                    let maximum = model
                        .population_bound(&population.key)
                        .map(|bound| bound.maximum);
                    (
                        population.key.clone(),
                        state_clause::PopulationDomain {
                            object,
                            ordinal,
                            maximum,
                        },
                    )
                })
        })
        .collect()
}

/// The `model`/`object_type` node of the object type `object`.
fn object_node_of(
    object_types: &BTreeMap<filament_checked::key::DeclarationKey, filament_exact::EffectiveId>,
    object_nodes: &BTreeMap<filament_checked::key::DeclarationKey, filament_exact::NodeKey>,
    object: filament_exact::EffectiveId,
) -> Option<filament_exact::NodeKey> {
    object_types
        .iter()
        .find_map(|(declaration, id)| (id == &object).then_some(declaration))
        .and_then(|declaration| object_nodes.get(declaration))
        .cloned()
}

/// ADR-012 §15.7: the domain key of `domain` from the admitted models'
/// object types and their `model`/`object_type` nodes: the one place a
/// checked graph's `population_key` and the emitted `temporal-satisfaction`
/// record build it.
fn population_domain_key(
    object_types: &BTreeMap<filament_checked::key::DeclarationKey, filament_exact::EffectiveId>,
    object_nodes: &BTreeMap<filament_checked::key::DeclarationKey, filament_exact::NodeKey>,
    domain: state_clause::PopulationDomain,
) -> Result<
    filament_semantic_value::bound::DomainKey,
    filament_semantic_value::catalog::InternalFault,
> {
    let node =
        object_node_of(object_types, object_nodes, domain.object.clone()).ok_or_else(|| {
            filament_semantic_value::catalog::InternalFault::new(
                "check.population-domain",
                "member-type-has-a-model-node",
            )
        })?;
    state_clause::population_key(&domain, node)
}

enum ClauseExpressionTarget<'a> {
    Expected(Option<&'a ValueType>),
    Conversion(&'a ValueType),
}

impl FslCheckedGraph {
    /// Every checked predicate call, operation-contract reference and
    /// temporal-obligation reference, in source order. Each row retains its
    /// referring declaration, authored name, exact syntax site and resolved
    /// target; an imported predicate additionally names its library. An
    /// attributed refusal makes the graph incomplete, in which case this
    /// returns an empty slice rather than exposing partial rows.
    pub fn dependency_references(&self) -> &[CheckedDependencyReference] {
        if self.protocol_refusals.is_empty() && self.unit_refusals.is_empty() {
            &self.dependency_references
        } else {
            &[]
        }
    }

    /// The checked protocol-class view imported refinements use to resolve
    /// one of this package's protocol clauses by name.
    pub(crate) fn imported_protocol_classes(
        &self,
        name: &str,
    ) -> Option<&refinement::ImportedProtocolClasses> {
        self.protocol_classes.get(name)
    }

    /// The exact lowering-owned clause key for an imported protocol name.
    pub(crate) fn protocol_clause_key(&self, name: &str) -> Option<&filament_exact::NodeKey> {
        self.protocol_node_keys
            .get(name)
            .and_then(|keys| keys.clause.as_ref())
    }

    /// FSL's typed equality facts, keyed by their lowered application node
    /// and source occurrence. Distinct occurrences may share a structural
    /// node key while retaining different authored conversion decisions.
    pub fn equality_producer_data(
        &self,
    ) -> &BTreeMap<
        (
            filament_exact::NodeKey,
            filament_semantic_value::location::ExpressionLocation,
        ),
        ir::EqualityProducerData,
    > {
        &self.equality_producer_data
    }

    /// Exact identity witnesses for each equality application occurrence.
    ///
    /// The keys are the application `NodeKey` selected by lowering and its
    /// authored `Location`; equality nodes may share a structural key while
    /// retaining separate occurrence witnesses.
    pub fn equality_producer_identities(
        &self,
    ) -> &BTreeMap<
        (
            filament_exact::NodeKey,
            filament_semantic_value::location::ExpressionLocation,
        ),
        ir::EqualityProducerIdentity,
    > {
        &self.equality_producer_identities
    }

    /// Producer-linked dispatch decisions keyed by exact application and source occurrence.
    pub fn dispatch_producer_decisions(
        &self,
    ) -> &BTreeMap<
        (
            filament_exact::NodeKey,
            filament_semantic_value::location::ExpressionLocation,
        ),
        ir::DispatchProducerDecision,
    > {
        &self.dispatch_producer_decisions
    }

    /// Checked time sources of this package, in declaration order.
    pub fn time_sources(&self) -> &[ModelTimeSource] {
        &self.time_sources
    }

    /// FR-251: the exact scale of a checked time unit to seconds, or the
    /// checked reason the name is not a linear time unit.
    pub fn time_unit_scale(&self, unit: &str) -> Result<&filament_exact::Rational, TimeUnitCause> {
        self.time_units.scale(unit)
    }
    /// FR-380: every `bound` declaration of the unit, ascending by label.
    pub fn population_bounds(&self) -> &[CheckedPopulationBound] {
        &self.population_bounds
    }

    /// The synthetic packages of the unit's own `object` declarations
    /// (FR-569), which have no document.
    #[must_use]
    pub fn source_packages(&self) -> &[crate::model::domain_package::DomainPackage] {
        &self.source_packages
    }

    /// Authored identity-field names for each checked source object type.
    /// The key is the synthetic source package's declaration key; no field
    /// name is re-derived from a rendered identity.
    pub fn source_object_identity_fields(
        &self,
    ) -> &BTreeMap<filament_checked::key::DeclarationKey, Vec<String>> {
        &self.source_object_identity_fields
    }

    /// The packages an admission of this package's observations
    /// re-normalizes: [`Self::model_selections`] and [`Self::source_packages`].
    #[must_use]
    pub fn model_inputs(&self) -> crate::model::observation::ModelSelections<'_> {
        crate::model::observation::ModelSelections::new(
            &self.model_selections,
            &self.source_packages,
        )
        .with_clock_places(&self.timed_models)
        .with_clock_declaration_table(&self.clock_declaration_table)
    }

    /// The complete clock declaration table validated before S3 publication.
    pub fn clock_declaration_table(
        &self,
    ) -> &crate::model::clock_reference::normalization::ClockDeclarationTable {
        &self.clock_declaration_table
    }

    fn check_clock_declaration_table(&mut self) -> Result<(), Vec<SemanticCheckRefusal>> {
        use crate::model::clock_reference::normalization::{
            ClockDeclarationResolutionError, ClockDeclarationTable, SourceDeclarations,
        };

        if self.timed_models.is_empty() {
            return Ok(());
        }
        let internal = |fault| {
            vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                    fault,
                )))),
            }]
        };
        let declarations = SourceDeclarations::from_graph(self).map_err(internal)?;
        let mut entries = Vec::new();
        let mut run_places = Vec::new();
        let mut locations = BTreeMap::new();
        for model in self.timed_models.iter() {
            let Some(index) = self
                .time_sources
                .iter()
                .position(|source| model.is_timed_by(source))
            else {
                return Err(internal(
                    filament_semantic_value::catalog::InternalFault::new(
                        "clock-declaration-table",
                        "checked-clock-model-has-its-time-source",
                    ),
                ));
            };
            let location = root(Origin::TypeDeclaration {
                name: time_source_origin(index),
            });
            let resolution = |error| {
                vec![SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(match error {
                        ClockDeclarationResolutionError::Ambiguous(ambiguity) => {
                            CheckCause::AmbiguousClockDeclaration(ambiguity)
                        }
                        ClockDeclarationResolutionError::Fault(fault) => {
                            CheckCause::InternalFault(Box::new(KeyFault::StageFault(fault)))
                        }
                    }),
                }]
            };
            for (clock, node) in model.clocks().iter().zip(model.place_nodes()) {
                if clock.slots().any(|shape| shape.map) {
                    continue;
                }
                let template = declarations.clock_template(clock).map_err(resolution)?;
                let origin = declarations.clock_origin(clock).map_err(resolution)?;
                locations.insert(origin.clone(), location.clone());
                run_places.push((node.clone(), clock.owner(), template.clone()));
                entries.push((template, origin));
            }
        }
        self.clock_declaration_table = ClockDeclarationTable::from_entries(entries)
            .map_err(|collision| {
                vec![SemanticCheckRefusal {
                    location: locations
                        .remove(&collision.second)
                        .unwrap_or_else(|| root(Origin::Expression)),
                    cause: Box::new(CheckCause::DuplicateClockDeclaration(Box::new(collision))),
                }]
            })?
            .with_source_declarations(declarations)
            .with_run_places(run_places)
            .map_err(internal)?;
        Ok(())
    }

    /// ADR-011 §2.4: the selection of each domain package this package was
    /// checked against, ascending by identity: the lock's
    /// `model_selections`.
    pub fn model_selections(&self) -> &[DomainPackageRef] {
        &self.model_selections
    }

    /// The identity of the domain package that owns the obligation `claim`
    /// names, FR-621's certificate `model` (FSpec FR-201, FR-412): the package
    /// of a temporal clause's `over` object type, else the package's one model
    /// selection. `None` when the claim names no single owning package: a
    /// package with no model selection, or several and a claim with no `over`
    /// object type.
    pub fn owning_model<'a>(&'a self, claim: &'a filament_exact::NodeKey) -> Option<&'a str> {
        let over = self
            .temporal_clauses()
            .iter()
            .find(|clause| clause.identity() == *claim)
            .and_then(|clause| match &clause.clause().over().1 {
                ValueType::Reference(object_type) => Some(object_type.original().package()),
                _ => None,
            });
        let hybrid = self
            .hybrid_claim_sites()
            .iter()
            .any(|site| &site.identity == claim)
            .then(|| claim.package());
        over.or(hybrid).or_else(|| match self.model_selections() {
            [selection] => Some(selection.identity.as_str()),
            _ => None,
        })
    }

    /// FR-081/FR-400: the completed effective declaration view for each
    /// selected model alias, as produced during S3 admission. Package
    /// emission reads these retained views rather than normalizing source
    /// documents a second time.
    pub fn selected_model_views(
        &self,
    ) -> &BTreeMap<String, crate::model::normalize::EffectiveView> {
        &self.selected_views
    }

    /// The model-intake declaration and field rows, validated against the
    /// IR package admitted from this checked graph's selected documents,
    /// charged to the caller's `budget`.
    pub fn selected_exact_identities(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<
        filament_contract_model::SelectedExactIdentities,
        filament_contract_model::ExactTypeProjectionError,
    > {
        crate::model::intake::selected_exact_identities_from_rows(
            package,
            &self.selected_exact_identity_rows.0,
            &self.selected_exact_identity_rows.1,
            budget,
        )
    }

    /// The FSL model-intake declaration rows carried by this checked graph.
    pub fn selected_exact_declaration_rows(
        &self,
    ) -> &[filament_contract_model::SelectedExactDeclarationRow] {
        &self.selected_exact_identity_rows.0
    }

    /// The FSL model-intake record-field rows carried by this checked graph.
    pub fn selected_exact_field_rows(&self) -> &[filament_contract_model::SelectedExactFieldRow] {
        &self.selected_exact_identity_rows.1
    }

    /// The selected tuple identities minted from the admitted domain packages.
    pub fn selected_tuple_declaration_rows(
        &self,
    ) -> &[filament_contract_model::SelectedTupleDeclarationRow] {
        &self.selected_tuple_declaration_rows
    }

    /// FR-496: the complete selected-document operation effect carrier,
    /// absent when no rows exist or a complete projection could not be formed.
    pub fn operation_effects(
        &self,
    ) -> Option<&[filament_contract_model::CheckedOperationEffectRow]> {
        self.operation_effects.as_deref()
    }

    /// FR-576: one row per operation FR-496 keys, on the same key, naming the
    /// function index of the operation's body clause function or its explicit
    /// absence. Absent when there are no rows or a body could not be formed.
    pub fn operation_bodies(&self) -> Option<&[CheckedOperationBody]> {
        self.operation_bodies.as_deref()
    }

    /// Source-owned units whose declaration owner and Exact identity were
    /// retained during checking.
    pub fn source_unit_nodes(&self) -> impl Iterator<Item = &TimeNominalNode> {
        self.time_units.source_units()
    }

    /// Source-owned time dimensions and units required by retained
    /// schedulability claim literals.
    pub fn source_time_nominal_nodes(&self) -> impl Iterator<Item = &TimeNominalNode> {
        self.time_units.source_nominal_nodes()
    }

    /// The checked declaration and effective member types for a population
    /// node, when it is one of this package's selected model declarations.
    pub fn protocol_population_types(
        &self,
        node: &filament_exact::NodeKey,
    ) -> Option<(
        &filament_checked::key::DeclarationKey,
        &[filament_exact::EffectiveId],
    )> {
        self.protocol_population_types
            .get(node)
            .map(|(declaration, members)| (declaration, members.as_slice()))
    }

    /// The identity of the domain package the model `model` selects, where
    /// `model` names it as [`ModelTimeSource::model`] and
    /// [`CheckedTerminal::model`] do: the alias of the `model` declaration
    /// that selects it, or the package identity when no alias names it.
    /// `None` for a name no selection carries, and for an alias two units
    /// bind to two packages, which names none (FR-480 "Selections and
    /// imports"): a caller that holds a package identity reads it from its
    /// own record, such as [`ProbabilisticOperation::key`].
    pub fn model_package_identity(&self, model: &str) -> Option<&str> {
        self.model_names
            .read(model, None)
            .map(abstraction::ModelNames::package)
            .or_else(|| {
                self.model_selections
                    .iter()
                    .find(|selection| selection.identity == model)
                    .map(|selection| selection.identity.as_str())
            })
    }

    /// FSpec FR-322: each selection with its `model_root` node key, in
    /// `model_selections` order.
    pub fn model_roots(
        &self,
    ) -> impl Iterator<Item = (&DomainPackageRef, filament_exact::NodeKey)> {
        self.model_selections
            .iter()
            .zip(self.model_roots.iter().cloned())
    }

    /// The source selection location that owns each `model_root`, in the
    /// same order as [`Self::model_roots`].
    pub fn model_root_locations(&self) -> &[filament_semantic_value::location::ExpressionLocation] {
        &self.model_root_locations
    }

    /// FR-110: the header-selectable layers the unit's header profiles
    /// resolved to, ascending. The lock's `definition_selections` hold the
    /// `requires` closure of these.
    pub fn header_layers(&self) -> &[crate::value::layer::HeaderLayer] {
        &self.header_layers
    }

    /// Whether the source selected `filament.assurance.certified/v1`.
    #[implements("FR-1052-AC-17")]
    pub fn assurance_profile_selected(&self) -> bool {
        self.assurance_profile_selected
    }

    /// FR-110 "Extension selection": the extension definitions the unit
    /// selects, ascending by `(authority, identity)`. The lock's
    /// `definition_selections` end with these rows.
    pub fn extension_selections(&self) -> &[filament_semantic_value::selection::DefinitionRef] {
        &self.extension_selections
    }

    /// The selected extensions' definitions as IR's reader holds them, in
    /// the order of [`Self::extension_selections`].
    pub fn extension_definitions(&self) -> &[filament_contract_model::CheckedExtensionDefinition] {
        &self.extension_definitions
    }

    /// FR-001: the canonical first `RawSourceRef` of the checked package,
    /// retained for the single-source compatibility accessor. Multi-unit
    /// consumers should use [`Self::sources`] and owner-aware regions.
    pub fn source(&self) -> &fsl_foundation::source::provenance::RawSourceRef {
        &self.source
    }

    /// Every source reference contributing a declaration, in canonical
    /// `(authority, identity)` order.
    pub fn sources(&self) -> Vec<&fsl_foundation::source::provenance::RawSourceRef> {
        self.sources.iter().collect()
    }

    /// The raw source document that declared a source-owned name.
    pub fn source_owner(
        &self,
        declaration: &str,
    ) -> Option<&fsl_foundation::source::provenance::RawSourceRef> {
        self.source_owners.get(declaration)
    }

    /// The package manifest's top-level name this package was checked under:
    /// the `package` of every structural node id of the graph.
    pub fn package_name(&self) -> &str {
        &self.package_name
    }

    /// The actual checked graphs of this package's admitted direct imports.
    #[implements("FR-109-AC-16")]
    pub fn imported_graphs(&self) -> impl Iterator<Item = &Self> {
        self.scope()
            .imported_packages()
            .map(|import| import.graph.as_ref())
    }

    /// The source unit's checked import selected by its authored qualifier.
    /// Verification-plan claim resolution uses the qualifier rather than a
    /// declaration's final name, which may be exported by several libraries.
    #[implements("FSpec-FR-192-AC-13")]
    pub fn imported_graph_for_source(
        &self,
        source: &fsl_foundation::source::provenance::RawSourceRef,
        qualifier: &str,
    ) -> Option<&Self> {
        self.scope()
            .imported_for_source(Some(source), qualifier)
            .map(|import| import.graph.as_ref())
    }

    /// FR-753: the source-ordered verification plans that passed this
    /// package's S3 name, applicability, bound and cycle checks.
    pub fn verification_plans(&self) -> &[fsl_forms::VerificationPlanForm] {
        &self.verification_plans
    }

    /// The lowered nodes, for a test that re-keys one after the nodes bound
    /// to its old key were minted (FR-218-AC-9).
    #[cfg(any(test, feature = "test-support"))]
    pub fn semantic_graph_mut(&mut self) -> &mut SemanticGraph {
        &mut self.semantic_graph
    }

    /// FR-092/FR-093: every lowered, keyed node of this package's functions.
    pub fn semantic_graph(&self) -> &SemanticGraph {
        &self.semantic_graph
    }

    /// Original consuming roots, preserving claim occurrences and raw formula
    /// preorder repeats. Advancing the cursor requires the caller's allowance.
    #[implements("FR-531-AC-65")]
    pub fn use_location_roots(&self) -> SourceUseRoots<'_> {
        self.use_captures.roots(&self.occurrences)
    }

    /// The authored interval site and original source arena ordinal of the
    /// temporal operator occurrence located at `operator`, when its interval
    /// was written (FSpec FR-322 "Authored temporal interval members").
    pub fn authored_temporal_interval(
        &self,
        operator: &filament_semantic_value::location::ExpressionLocation,
    ) -> Option<(&filament_semantic_value::location::ExpressionLocation, u64)> {
        self.use_captures
            .operator_intervals
            .get(operator)
            .map(|(site, ordinal)| (site, *ordinal))
    }

    /// Borrow selected original application occurrences for one exact root.
    /// Setup and every subsequent advance use the same caller-owned budget.
    #[implements("FR-531-AC-65", "FR-531-AC-67")]
    pub fn use_locations<B: SourceUseBudget>(
        &self,
        declaration: &filament_exact::NodeKey,
        occurrence: &filament_exact::Origin,
        slot: filament_contract_model::CheckedUseLocationSlot,
        budget: &mut B,
    ) -> Result<SourceUseLocations<'_>, SourceUseRefusal<B::Error>> {
        self.use_captures
            .locations(&self.occurrences, declaration, occurrence, slot, budget)
    }

    /// FR-952: the mode the function at declaration `index` was checked under.
    pub fn function_check_mode(&self, index: usize) -> Option<CheckMode> {
        self.function_check_modes.get(&index).copied()
    }

    /// The producer-assigned graph identity of this checked expression.
    /// Equal operations can share a key at distinct source locations.
    /// Exact body clones retain their relationship to this graph.
    ///
    /// Local reads name their parameter node. Inline literals, dependency
    /// references, unlowered bodies and bodies belonging only to another
    /// graph return `None`. No identity is derived from a location or arena
    /// index, and querying never mutates the checked body or this graph.
    pub fn node_key(&self, node: CheckedNode<'_>) -> Option<&filament_exact::NodeKey> {
        let identity = node.body().identity();
        let owner = std::sync::Arc::as_ptr(identity) as usize;
        let retained = self.checked_node_keys.get(&owner)?;
        if !std::sync::Arc::ptr_eq(identity, &retained.owner) {
            return None;
        }
        retained.keys.get(node.id().index())?.as_ref()
    }

    /// NFR-011: the ceilings this package was checked under.
    pub fn effective_limits(&self) -> CheckingLimits {
        self.effective_limits
    }

    /// ADR-013 O-04: `node`'s `DeclarationKey`, read only from the model
    /// correspondence this package's own checking recorded (FR-088-AC-2).
    /// Node-id-keyed, never name-keyed (R-06/FR-088-AC-5): `FslCheckedGraph`
    /// exposes no accessor that takes a name and returns a node id or
    /// declaration.
    pub fn resolve_declaration(
        &self,
        node: filament_exact::NodeKey,
    ) -> Option<&filament_checked::key::DeclarationKey> {
        self.model_correspondence.resolve(node)
    }

    /// FR-192: the source document that owns a checked plan declaration.
    pub fn verification_plan_source(
        &self,
        name: &str,
    ) -> Option<&fsl_foundation::source::provenance::RawSourceRef> {
        self.source_owners.get(name)
    }

    /// FR-192: the domain key already resolved for a checked plan step.
    #[implements("FSpec-FR-192-AC-13", "FSpec-FR-192-AC-14")]
    pub fn verification_plan_domain_key(
        &self,
        plan_index: usize,
        step_index: usize,
    ) -> Option<&filament_checked::key::DeclarationKey> {
        self.verification_plan_domain_keys
            .get(plan_index)?
            .get(step_index)?
            .as_ref()
    }

    /// ADR-013 O-14/C-26 (PR #300 review finding 1): `node`'s own checked
    /// type descriptor, when this package admitted a composite or enum
    /// declaration that minted that node id. Node-id-keyed, never
    /// name-keyed (R-06), like every other accessor here.
    pub fn checked_type_node(&self, node: filament_exact::NodeKey) -> Option<&CheckedTypeNode> {
        self.type_nodes.get(&node)
    }

    /// Every checked type node this package admitted, in node-id order --
    /// the listing accessor a test or a future C-26 consumer uses to find a
    /// declaration's own minted node id without independently recomputing
    /// it (there is no name-keyed lookup, R-06).
    pub fn checked_type_nodes(&self) -> impl Iterator<Item = &CheckedTypeNode> {
        self.type_nodes.values()
    }

    /// Check a standalone expression over `parameters`, against `expected`
    /// when given, as a function or operation body (`ClauseKind::Body`).
    /// `pre(...)` refuses `wrong_snapshot`/`wrong-anchor` here: this is not
    /// an operation's postcondition, the only clause FR-153's anchor table
    /// admits it in. Use [`Self::check_postcondition_expression`] to check a
    /// real postcondition, where `pre(...)` is legal, or
    /// [`Self::check_clause_expression`] for any other [`ClauseKind`].
    pub fn check_expression(
        &self,
        parameters: Vec<(String, ValueType)>,
        expression: &Expression,
        expected: Option<&ValueType>,
        mode: CheckMode,
        limits: CheckingLimits,
    ) -> Result<CheckedExpression, SemanticCheckRefusal> {
        self.check_clause_expression(
            parameters,
            expression,
            expected,
            ClauseKind::Body,
            mode,
            limits,
        )
    }

    /// Check a standalone expression as an operation's postcondition
    /// (`ClauseKind::Postcondition`): identical to [`Self::check_expression`],
    /// except `pre(...)` is legal (FR-153's own anchor table;
    /// shared-grammar.md's caller-side anchor operations), subject to its
    /// own eligible-operand rule (FR-042's Behavior clause, `Typer`'s
    /// `Expression::Pre` arm).
    pub fn check_postcondition_expression(
        &self,
        parameters: Vec<(String, ValueType)>,
        expression: &Expression,
        expected: Option<&ValueType>,
        mode: CheckMode,
        limits: CheckingLimits,
    ) -> Result<CheckedExpression, SemanticCheckRefusal> {
        self.check_clause_expression(
            parameters,
            expression,
            expected,
            ClauseKind::Postcondition,
            mode,
            limits,
        )
    }

    /// Check a standalone expression over `parameters` as `clause_kind`,
    /// against `expected` when given. FR-151's dispatch-call restriction
    /// (TC-196 D06/D07) gates on `clause_kind`, not on syntax alone; `pre(...)`
    /// is legal exactly when `clause_kind` is [`ClauseKind::Postcondition`]
    /// (`Typer`'s `Expression::Pre` arm).
    pub fn check_clause_expression(
        &self,
        parameters: Vec<(String, ValueType)>,
        expression: &Expression,
        expected: Option<&ValueType>,
        clause_kind: ClauseKind,
        mode: CheckMode,
        limits: CheckingLimits,
    ) -> Result<CheckedExpression, SemanticCheckRefusal> {
        self.check_clause_expression_inner(
            parameters,
            expression,
            clause_kind,
            mode,
            limits,
            ClauseExpressionTarget::Expected(expected),
        )
    }

    /// Check a quantity expression and append an explicit conversion to
    /// `target_unit`, including a compound unit retained by this checked
    /// graph. Unlike source `convert<Quantity<U>>`, this programmatic entry
    /// accepts a unit identity directly. The source expression and every
    /// frame parameter are still checked normally; the target must be held
    /// by this graph and dimension-compatible with the source.
    pub fn check_quantity_conversion(
        &self,
        parameters: Vec<(String, ValueType)>,
        expression: &Expression,
        target_unit: filament_exact::UnitId,
        clause_kind: ClauseKind,
        mode: CheckMode,
        limits: CheckingLimits,
    ) -> Result<CheckedExpression, SemanticCheckRefusal> {
        let target = ValueType::Quantity(target_unit);
        self.check_clause_expression_inner(
            parameters,
            expression,
            clause_kind,
            mode,
            limits,
            ClauseExpressionTarget::Conversion(&target),
        )
    }

    fn check_clause_expression_inner(
        &self,
        parameters: Vec<(String, ValueType)>,
        expression: &Expression,
        clause_kind: ClauseKind,
        mode: CheckMode,
        limits: CheckingLimits,
        target: ClauseExpressionTarget<'_>,
    ) -> Result<CheckedExpression, SemanticCheckRefusal> {
        let location = root(Origin::Expression);
        // A single-expression entry: one expression per call, so a fresh
        // counter is the whole bound, not a package total.
        let mut nodes = 0_u64;
        let typer = Typer::new(
            &self.scope,
            &self.functions.signatures,
            limits,
            &mut nodes,
            clause_kind,
        );
        let mut meter = filament_exact::Meter::new(family::SCALAR_LIMITS_UNLIMITED);
        let mut diagnostics = crate::family::DiagnosticSink::default();
        let mut scopes = crate::family::ScopeStack::default();
        let stage_limits = crate::family::StageLimits {
            input_bytes: limits.input_bytes(),
            node_count: limits.nodes(),
        };
        let mut cx = crate::family::CheckContext::new(
            &self.scope,
            stage_limits,
            &mut meter,
            &mut diagnostics,
            &mut scopes,
        );
        let mut typer = typer.with_context(cx.reborrow(&self.scope));
        typer.include_formed_units(&self.evaluation_units);
        bind_parameters(&mut typer, &parameters, &location)?;
        let root = match target {
            ClauseExpressionTarget::Conversion(target) => {
                let converted = typer.infer_conversion(expression, target, &location)?;
                typer.finish_body(converted)
            }
            ClauseExpressionTarget::Expected(expected) => match expected {
                Some(expected) => {
                    typer.check_declared_type(expected, &location)?;
                    typer.check_as(expression, expected, &location)?
                }
                None => typer.infer(expression, None, &location)?,
            },
        };
        let slots = typer.slots();
        Definedness::new(
            parameters.len(),
            &self.dispatch_tables,
            &self.scope.dispatch_operations,
        )
        .with_check_mode(mode)
        .check(root.root())?;
        let formed_units =
            FormedUnits::identify(&typer.into_formed_units()).map_err(|identity| {
                SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::Identity(identity)),
                }
            })?;
        Ok(CheckedExpression {
            graph_identity: self.graph_identity.clone(),
            parameters,
            root,
            slots,
            formed_units,
            effective_limits: limits,
        })
    }

    /// FR-104: the checked state clause declared `name`. Clauses and
    /// functions share one namespace, so a name names at most one
    /// declaration of either.
    pub fn state_clause(&self, name: &str) -> Option<&CheckedStateClause> {
        self.state_clauses.iter().find(|clause| clause.name == name)
    }

    /// FR-104: every checked state clause, in declaration order.
    pub fn state_clauses(&self) -> &[CheckedStateClause] {
        &self.state_clauses
    }

    /// FR-165: the checked state-graph claim declared `name`.
    pub fn state_graph_claim(&self, name: &str) -> Option<&CheckedStateGraphClaim> {
        self.state_graph_claims
            .iter()
            .find(|claim| claim.name() == name)
    }

    /// FR-165: every checked state-graph claim, in declaration order.
    pub fn state_graph_claims(&self) -> &[CheckedStateGraphClaim] {
        &self.state_graph_claims
    }

    /// FR-1036: each checked synthesis declaration's authored name, whole
    /// source span and emitted node identity.
    pub fn synthesis_claims(&self) -> &[CheckedSynthesisClaim] {
        &self.synthesis_claims
    }

    /// FR-754: the checked expressions and domain for each synthesis claim.
    pub fn syntheses(&self) -> &[CheckedSynthesis] {
        &self.syntheses
    }

    /// FSpec FR-819: the checked hybrid plan declarations, whose real-valued
    /// goals do not use the finite-value synthesis request projection.
    pub fn hybrid_syntheses(&self) -> &[CheckedHybridSynthesis] {
        &self.hybrid_syntheses
    }

    /// FR-447: every checked hybrid model, in declaration order.
    pub fn hybrid_models(&self) -> &[CheckedHybridModel] {
        &self.hybrid_models
    }

    /// FR-447: every checked hybrid claim, in declaration order.
    pub fn hybrid_claims(&self) -> &[CheckedHybridClaim] {
        &self.hybrid_claims
    }

    /// FSpec FR-322-AC-344: the node, `claim` occurrence and declared name of
    /// each checked hybrid claim, in declaration order.
    pub fn hybrid_claim_sites(&self) -> &[ClauseSite] {
        &self.hybrid_claim_sites
    }

    /// FR-185: the package's checked random parameters, rewards and
    /// workloads.
    pub fn probabilistic_model(&self) -> &CheckedProbabilisticModel {
        &self.probabilistic
    }

    /// The source-free probabilistic model projections consumed by evaluator
    /// paths.
    pub fn evaluator_probabilistic_model(
        &self,
    ) -> &filament_checked::model::probabilistic::CheckedProbabilisticModel {
        &self.evaluator_probabilistic
    }

    /// FSL FR-246: the package's checked task sets and the schedulability
    /// and response claims over them.
    pub fn task_sets(&self) -> &CheckedTaskSets {
        &self.task_sets
    }

    /// The source-free task-set projections consumed by evaluator paths.
    pub fn evaluator_task_sets(&self) -> &filament_checked::model::task::CheckedTaskSets {
        &self.evaluator_task_sets
    }

    /// FR-103/FR-702: each checked model operation contract, in its source
    /// order, retained for the corresponding operation invocation run.
    pub fn operation_clauses(&self) -> &[operation_clause::CheckedOperationClause] {
        &self.operation_clauses
    }

    /// FR-366: every checked type-level invariant.
    pub fn type_invariants(&self) -> &[CheckedTypeInvariant] {
        &self.type_invariants
    }

    /// The source-free type-invariant values consumed by evaluator paths.
    pub fn evaluator_type_invariants(
        &self,
    ) -> &[filament_checked::model::type_invariant::CheckedTypeInvariant] {
        &self.evaluator_type_invariants
    }

    /// FR-124: the intended terminal states of each selected model, by alias
    /// in ascending order.
    pub fn terminals(&self) -> &[CheckedTerminal] {
        &self.terminals
    }
    /// FR-569: the node of the type of the data parameter `parameter` of the
    /// operation `operation` of the source object `object`.
    pub fn source_parameter_node(
        &self,
        object: &filament_exact::NodeKey,
        operation: &str,
        parameter: &str,
    ) -> Option<&filament_exact::NodeKey> {
        self.source_parameter_nodes.get(&(
            object.clone(),
            operation.to_owned(),
            parameter.to_owned(),
        ))
    }

    /// FR-367 "Member entries": the authored members of the source record,
    /// tuple or union `key` when it holds a clock directly.
    pub fn source_clock_members(
        &self,
        key: &filament_exact::NodeKey,
    ) -> Option<&SourceClockMembers> {
        self.source_clock_members.get(key)
    }

    /// FR-230: the checked timed model of each time source, in time-source
    /// order.
    pub fn timed_models(&self) -> &[TimedModel] {
        &self.timed_models
    }

    /// FR-230: the checked timed model of the model alias `model`; `None`
    /// when several packages are timed under it (use
    /// [`Self::timed_model_in`]).
    pub fn timed_model(&self, model: &str) -> Option<&TimedModel> {
        let mut found = self
            .timed_models
            .iter()
            .filter(|timed| timed.model() == model);
        let only = found.next()?;
        found.next().is_none().then_some(only)
    }

    /// FR-230, FR-480-AC-22: the checked timed model of the model alias
    /// `model` on the package `package`.
    #[implements("FR-480-AC-22")]
    pub fn timed_model_in(&self, model: &str, package: &str) -> Option<&TimedModel> {
        self.timed_models
            .iter()
            .find(|timed| timed.model() == model && timed.model_node().package() == package)
    }

    /// FR-124: the intended terminal states of the model `alias`; `None` when
    /// no selected model has that alias, or when several packages are
    /// selected under it (use [`Self::terminal_in`]).
    pub fn terminal(&self, alias: &str) -> Option<&CheckedTerminal> {
        let mut found = self
            .terminals
            .iter()
            .filter(|terminal| terminal.model == alias);
        let only = found.next()?;
        found.next().is_none().then_some(only)
    }

    /// FR-124, FR-480-AC-22: the intended terminal states of the model
    /// `alias` on the package `package`.
    #[implements("FR-480-AC-22")]
    pub fn terminal_in(&self, alias: &str, package: &str) -> Option<&CheckedTerminal> {
        self.terminals
            .iter()
            .find(|terminal| terminal.model == alias && terminal.package == package)
    }

    /// FR-135 to FR-137: every checked refinement, in declaration order.
    pub fn refinements(&self) -> &[CheckedRefinement] {
        &self.refinements
    }

    /// FR-113: every checked protocol declaration, in declaration order.
    pub fn protocols(&self) -> &[CheckedProtocol] {
        &self.protocols
    }

    /// FR-488: every emitted hyper clause over `behaviours`, in declaration
    /// order, each with its `claim` occurrence.
    pub fn hyper_clauses(&self) -> &[hyper_clause::CheckedHyperClause] {
        &self.hyper_nodes
    }

    /// FR-898: every emitted finite trace-set hyper clause, in declaration
    /// order, each with its `claim` occurrence.
    pub fn finite_hyper_clauses(&self) -> &[hyper_clause::CheckedFiniteHyperClause] {
        &self.finite_hyper_nodes
    }

    /// FR-898: the checked finite-hyper body as a standalone expression
    /// owned by this graph, ready for one tuple's field values.
    pub fn finite_hyper_expression(&self, name: &str) -> Option<CheckedExpression> {
        let clause = self
            .finite_hyper_nodes
            .iter()
            .find(|clause| clause.name() == name)?;
        Some(CheckedExpression {
            graph_identity: self.graph_identity.clone(),
            parameters: clause.body_parameters().to_vec(),
            root: clause.typed_body().clone(),
            slots: clause.body_slots(),
            formed_units: self.evaluation_units.clone(),
            effective_limits: self.effective_limits,
        })
    }

    /// FR-180: every admitted `relation` declaration, in source order, with
    /// its keyed V2 step-relation claim identity.
    pub fn step_relations(&self) -> &[hyper_clause::CheckedModelRelation] {
        &self.step_relations
    }

    /// FR-337: every emitted temporal clause, in declaration order.
    pub fn temporal_clauses(&self) -> &[TemporalClauseNode] {
        &self.temporal_clauses
    }

    /// Replace, after S3, the guard `a and b` of temporal clause `clause` by
    /// `b` alone: the guard of a hand-built package (FR-315-AC-58), whose
    /// definedness obligation `a` discharged and no checked source guard
    /// leaves open. Test-support only.
    ///
    /// # Panics
    ///
    /// If there is no such clause, it has no guard, or its guard is no
    /// conjunction.
    #[cfg(any(test, feature = "test-support"))]
    pub fn drop_temporal_guard_left_conjunct_after_s3(&mut self, clause: usize) {
        let (guard, _) = self.temporal_clauses[clause]
            .guard
            .as_mut()
            .expect("a guarded clause");
        let NodeKind::Connective(filament_checked::node::Connective::And, _, _, right) =
            *guard.root().kind()
        else {
            panic!("the guard is a conjunction");
        };
        guard.cut_back_to(right);
    }

    /// FR-113: the checked protocol declared `name`, or `None`.
    pub fn protocol(&self, name: &str) -> Option<&CheckedProtocol> {
        self.protocols.iter().find(|protocol| protocol.name == name)
    }

    /// FR-383: typed refusals attributed to individual protocol declarations.
    pub fn protocol_refusals(&self) -> &[ProtocolCheckRefusal] {
        &self.protocol_refusals
    }

    /// Unit-level state-clause refusals preserved by the protocol
    /// continuation check. Ordinary check operations still return these as
    /// primary refusals.
    pub fn unit_refusals(&self) -> &[SemanticCheckRefusal] {
        &self.unit_refusals
    }

    /// The source region of the first unit-level refusal, when the caller
    /// resolved it.
    pub fn unit_refusal_region(&self) -> Option<&SourceRegion> {
        self.unit_refusal_region.as_ref()
    }

    /// This graph with `refusals` as its unit-level refusals, the first one
    /// located at `region`: the protocol continuation check returns a refused
    /// state clause here instead of failing, and the caller reports it as it
    /// reports a primary refusal (a call whose dispatch family did not link,
    /// FR-302).
    ///
    /// An empty `refusals` leaves the graph as it is: this method can report
    /// a refusal again, never clear one.
    #[must_use]
    pub fn with_unit_refusals(
        mut self,
        refusals: Vec<SemanticCheckRefusal>,
        region: Option<SourceRegion>,
    ) -> Self {
        if !refusals.is_empty() {
            self.unit_refusals = refusals;
            self.unit_refusal_region = region;
        }
        self
    }

    /// FR-383: protocol names in declaration order, including refused ones.
    pub fn protocol_order(&self) -> &[String] {
        &self.protocol_order
    }

    /// FR-390's keyed protocol member identities, read by the selected
    /// protocol's declaration name. The mapping contains no expression
    /// bodies; evaluation resolves those from this graph's checked protocol.
    pub fn protocol_node_keys(&self, name: &str) -> Option<&CheckedProtocolNodeKeys> {
        self.protocol_node_keys.get(name)
    }

    /// FR-115 (ADR-017 PF-3): the operation `model::object::operation`
    /// names, resolved once against this package: `model` to the domain
    /// package selection its `model` declaration binds, and `object` to the
    /// object type of that package whose artifact id it is. `operation`
    /// stays an identifier, looked up under the resolved declaration key by
    /// [`Self::operation_frame`]. `None` when the alias or the type does not
    /// resolve; the entry then reports `missing_declaration`/`missing-name`.
    pub fn resolve_operation(
        &self,
        model: &Identifier,
        object: &Identifier,
        operation: &Identifier,
    ) -> Option<OperationSelection> {
        let object = self.model_owners.read(model.as_str(), None)?.get(object)?;
        Some(OperationSelection {
            object: object.clone(),
            operation: operation.clone(),
        })
    }

    /// [`Self::resolve_operation`] over the unit's own source object types
    /// (FR-569), which are written without a model alias.
    pub fn resolve_source_operation(
        &self,
        object: &Identifier,
        operation: &Identifier,
    ) -> Option<OperationSelection> {
        let object = self
            .model_owners
            .read(source_model::ALIAS, None)?
            .get(object)?;
        Some(OperationSelection {
            object: object.clone(),
            operation: operation.clone(),
        })
    }

    /// The checked anchor of the operation named by `object` and
    /// `operation_name` in this unit's source model, when a clause or attempt
    /// admitted one. The caller supplies the checked declaration key and the
    /// operation name retained by its source package record.
    pub fn source_operation_anchor(
        &self,
        object: &filament_checked::key::DeclarationKey,
        operation_name: &str,
    ) -> Option<filament_exact::NodeKey> {
        let context = self.owner_types.get(object)?.clone();
        let crate::model::operation::OperationLookup::Declared {
            declaring,
            operation,
        } = self
            .scope
            .operations()
            .resolve(self.scope.types(), context, operation_name)
        else {
            return None;
        };
        self.operation_frames
            .iter()
            .find(|frame| {
                frame.operation.declaring == declaring
                    && frame.operation.declaration.name() == operation.name()
            })
            .map(CheckedOperationFrame::anchor)
    }

    /// FR-116, FR-121: whether `object` names a declaration of the `model`
    /// alias's package that is no operation owner (a value type, an enum, a
    /// record, ...), as against naming nothing or an object type, a process
    /// or a state machine. FSpec FR-323 refuses such a `frame_operation`
    /// `malformed-declaration`.
    pub fn names_non_owner_declaration(&self, model: &Identifier, object: &Identifier) -> bool {
        self.model_non_owners
            .read(model.as_str(), None)
            .is_some_and(|names| names.contains(object))
    }

    /// FR-121: the operation owner `declaring` (the declaring type of a
    /// [`ClauseOperation`], found through the effective view's AD-006
    /// original declaration: an object type, a process or a state machine)
    /// under its artifact id in the domain package the `model` alias binds.
    /// `None` when the alias binds no package, or `declaring` is no
    /// operation owner of that package.
    pub fn declaring_object(
        &self,
        model: &Identifier,
        declaring: filament_exact::EffectiveId,
    ) -> Option<&Identifier> {
        self.model_owners
            .read(model.as_str(), None)?
            .iter()
            .find_map(|(artifact, declaration)| {
                (self.owner_types.get(declaration) == Some(&declaring)).then_some(artifact)
            })
    }

    /// FSpec FR-331: the names of the object type `owner`'s own fields in
    /// ascending UTF-8 byte order -- its declared data attributes and the
    /// clock-count fields its `time` declarations stand for, one sequence
    /// (a clock-count field is one of the declaring type's own fields).
    /// `None` when `owner` is not an admitted object type.
    pub fn own_field_names(&self, owner: &filament_exact::EffectiveId) -> Option<Vec<String>> {
        let mut names: Vec<String> = self
            .scope
            .types()
            .object_type(owner.clone())?
            .attributes()
            .iter()
            .map(|field| field.name().to_owned())
            .collect();
        for timed in self.timed_models.iter() {
            for clock in timed.clocks() {
                if clock.owner() != *owner {
                    continue;
                }
                if let Some(PlaceStep::Field(name)) = clock.path().first() {
                    names.push(name.clone());
                }
            }
        }
        // `str`'s `Ord` is UTF-8 byte order.
        names.sort_unstable();
        names.dedup();
        Some(names)
    }

    /// FSpec FR-331: the ordinal `f` of the own field `name` of `owner` in
    /// [`Self::own_field_names`], the `f` of the member path `[0, f]`.
    pub fn own_field_ordinal(
        &self,
        owner: &filament_exact::EffectiveId,
        name: &str,
    ) -> Option<usize> {
        self.own_field_names(owner)?
            .binary_search_by(|own| own.as_str().cmp(name))
            .ok()
    }

    /// ADR-012 §15.4: the domain key of the state field `field` of the
    /// object type `object` of the `model` alias -- the object type node
    /// that *declares* the field, and path `[0, f]`, `f` the field's ordinal
    /// among that type's own field declarations in ascending field-name
    /// UTF-8 byte order. `field` resolves in `object`'s effective attribute
    /// set, so an inherited field is keyed under its declaring type, never
    /// under the subtype it was named through, and reordering declarations
    /// in source shifts no key. `Ok(None)` when the alias, the object type
    /// or the field does not resolve.
    pub fn field_domain(
        &self,
        model: &Identifier,
        object: &Identifier,
        field: &Identifier,
    ) -> Result<
        Option<filament_semantic_value::bound::DomainKey>,
        filament_semantic_value::catalog::InternalFault,
    > {
        let Some(context) = self
            .model_objects
            .read(model.as_str(), None)
            .and_then(|objects| objects.get(object))
            .and_then(|declaration| self.object_types.get(declaration))
        else {
            return Ok(None);
        };
        let types = self.scope.types();
        let Some(attribute) = types.attribute(context.clone(), field.as_str()) else {
            return Ok(None);
        };
        let fault = |invariant| {
            filament_semantic_value::catalog::InternalFault::new("check.field-domain", invariant)
        };
        let declaring = attribute.owner();
        let node = self
            .object_types
            .iter()
            .find_map(|(declaration, id)| (id == &declaring).then_some(declaration))
            .and_then(|declaration| self.object_nodes.get(declaration))
            .ok_or_else(|| fault("declaring-type-has-a-model-node"))?;
        let position = self
            .own_field_ordinal(&declaring, attribute.field().name())
            .ok_or_else(|| fault("field-is-declared-by-its-owner"))?;
        let ordinal = u32::try_from(position).map_err(|_| fault("field-ordinal-past-u32"))?;
        Ok(Some(filament_semantic_value::bound::DomainKey::Node {
            node: claims::wire(node.clone()),
            path: vec![0, ordinal],
        }))
    }

    /// ADR-012 §15.7: the domain key of the population `population` of the
    /// `model` alias -- `DomainKey::Population` with its canonical member
    /// type's `model`/`object_type` node and its ordinal among the
    /// package's population declarations in ascending `DeclarationKey`
    /// order, built by the same `population_key` a requirement record's
    /// population domain is. `Ok(None)` when the alias or the population
    /// does not resolve.
    pub fn population_domain(
        &self,
        model: &Identifier,
        population: &Identifier,
    ) -> Result<
        Option<filament_semantic_value::bound::DomainKey>,
        filament_semantic_value::catalog::InternalFault,
    > {
        let Some(domain) = self
            .model_populations
            .read(model.as_str(), None)
            .and_then(|populations| populations.get(population))
        else {
            return Ok(None);
        };
        self.population_key(domain.clone()).map(Some)
    }

    /// The declaration of the object type `id`, when the package admits one.
    pub fn object_type_key(
        &self,
        id: filament_exact::EffectiveId,
    ) -> Option<&filament_checked::key::DeclarationKey> {
        self.object_types
            .iter()
            .find_map(|(key, known)| (known == &id).then_some(key))
    }

    /// ADR-012 §15.7: the domain key of `domain`, a population a checked
    /// clause ranges over ([`TemporalClaim::populations`]): the one key
    /// [`Self::population_domain`] and a requirement record build.
    pub fn population_key(
        &self,
        domain: state_clause::PopulationDomain,
    ) -> Result<
        filament_semantic_value::bound::DomainKey,
        filament_semantic_value::catalog::InternalFault,
    > {
        population_domain_key(&self.object_types, &self.object_nodes, domain)
    }

    /// FR-115: the frame of the operation `selection` names, and its owner's
    /// identity. The operation resolves in the owner's
    /// effective view exactly as FR-104's Resolution resolves a clause's
    /// operation (`OperationTable::resolve`), so an inherited operation
    /// yields its declaring type's frame. `None` when the operation
    /// resolves to no single operation, or no clause or attempt of this unit
    /// names it (the package then holds no frame node for it, FR-105).
    ///
    /// Only [`Self::resolve_operation`] builds a selection; a formatted name
    /// does not select:
    /// ```compile_fail,E0308
    /// # fn select(graph: &fsl_semantics::CheckedGraph) {
    /// graph.operation_frame(&format!("Config::ConfigVersion::attemptUpdate"));
    /// # }
    /// ```
    pub fn operation_frame(
        &self,
        selection: &OperationSelection,
    ) -> Option<(filament_exact::EffectiveId, &CheckedOperationFrame)> {
        let context = self.owner_types.get(&selection.object)?.clone();
        let crate::model::operation::OperationLookup::Declared {
            declaring,
            operation,
        } = self.scope.operations().resolve(
            self.scope.types(),
            context.clone(),
            selection.operation.as_str(),
        )
        else {
            return None;
        };
        self.operation_frames
            .iter()
            .find(|frame| {
                frame.operation.declaring == declaring
                    && frame.operation.declaration.name() == operation.name()
            })
            .map(|frame| (context, frame))
    }

    /// FR-116: whether the operation `selection` names resolves to no single
    /// operation because two supertypes of its owner expose that name
    /// and neither is more derived than the other (FSpec FR-342
    /// `ambiguous_declaration`).
    pub fn operation_is_ambiguous(&self, selection: &OperationSelection) -> bool {
        let Some(context) = self.owner_types.get(&selection.object) else {
            return false;
        };
        matches!(
            self.scope.operations().resolve(
                self.scope.types(),
                context.clone(),
                selection.operation.as_str(),
            ),
            crate::model::operation::OperationLookup::Ambiguous(_)
        )
    }

    /// FR-115: the operation frame whose frame node identity is `frame`,
    /// the lookup the S6a `ProtocolClause` frame arm resolves its key by.
    /// Two operations share a frame node only when the node's content --
    /// declaring type, `modifies`, `creates` and `deletes` -- is equal
    /// (FR-105), so either one's effect is the same frame.
    pub fn operation_frame_by_identity(
        &self,
        frame: filament_exact::NodeKey,
    ) -> Option<&CheckedOperationFrame> {
        self.operation_frames
            .iter()
            .find(|operation| operation.frame == frame)
    }

    /// FSpec FR-485 "Forms": the operation frame whose
    /// `state`/`operation_anchor` node identity is `anchor`, the node a
    /// `frame` item's claim names.
    pub fn operation_frame_by_anchor(
        &self,
        anchor: filament_exact::NodeKey,
    ) -> Option<&CheckedOperationFrame> {
        self.operation_frames
            .iter()
            .find(|operation| operation.anchor == anchor)
    }

    /// The `state`/`operation_anchor` node of the operation `name` that
    /// `declaring` declares, when a clause or attempt of the unit names it.
    pub fn operation_anchor_of(
        &self,
        declaring: filament_exact::EffectiveId,
        name: &str,
    ) -> Option<filament_exact::NodeKey> {
        self.operation_frames
            .iter()
            .find(|frame| {
                frame.operation.declaring == declaring && frame.operation.declaration.name() == name
            })
            .map(|frame| frame.anchor.clone())
    }

    /// FR-107: the checked state clause whose minted node identity is
    /// `identity` (`CheckedStateClause::identity`) -- the accessor the S6a
    /// `ProtocolClause` evaluate hook resolves its bare identity key
    /// against, node-id-keyed like every other S6a lookup (R-06). `None`
    /// when no clause of this package mints that identity.
    pub fn state_clause_by_identity(
        &self,
        identity: filament_exact::NodeKey,
    ) -> Option<&CheckedStateClause> {
        self.state_clauses
            .iter()
            .find(|clause| clause.identity() == identity)
    }

    /// The first function named `name`, with its signature.
    fn function(&self, name: &str) -> Option<(&Signature, &CheckedFunction)> {
        self.functions.named(name)
    }

    /// Whether the package declares a function named `name`, including a
    /// function `check` synthesized from an operation `body` or a `pre`
    /// clause, which no plain call can name (FR-395 "Broken ownership").
    pub fn declares_function(&self, name: &str) -> bool {
        self.function(name).is_some()
    }

    /// The `deref(r).f` locations of a function body, or `None` for an
    /// undeclared name.
    pub fn dereferences(&self, function: &str) -> Option<Vec<Location>> {
        self.function(function)
            .map(|(_, function)| function.body.root().dereferences())
    }

    /// The `convert` losses of a function body, or `None` for an undeclared
    /// name.
    pub fn losses(&self, function: &str) -> Option<Vec<CollectionLoss>> {
        self.function(function)
            .map(|(_, function)| function.body.root().losses())
    }

    /// FR-065-AC-2: `name`'s checked identity, minted once at `check` and
    /// unchanged by anything else in the package. `None` for an undeclared
    /// name.
    pub fn function_identity(&self, name: &str) -> Option<filament_exact::NodeKey> {
        self.function(name)
            .map(|(_, function)| function.identity.clone())
    }

    /// FR-062-AC-2/FR-065-AC-3: the source location recorded for one
    /// occurrence (identity, role, ordinal) of a checked function
    /// declaration or function-application call, if `check` recorded one.
    pub fn occurrence(
        &self,
        identity: filament_exact::NodeKey,
        origin: &filament_exact::Origin,
    ) -> Option<&Location> {
        self.occurrences.resolve(identity, origin)
    }

    /// ADR-013 O-07: every occurrence `check` recorded, as (node, origin,
    /// location), ascending by node and role, each role in ordinal order.
    /// FR-093: every lowered node has at least one.
    pub fn occurrences(
        &self,
    ) -> impl Iterator<Item = (filament_exact::NodeKey, filament_exact::Origin, &Location)> {
        self.occurrences.iter()
    }

    /// The occurrences [`Self::occurrences`] yields at `location`, as
    /// (node, origin), in its order.
    pub fn occurrences_at(
        &self,
        location: &Location,
    ) -> &[(filament_exact::NodeKey, filament_exact::Origin)] {
        self.occurrences_by_location
            .get(location)
            .map_or(&[], Vec::as_slice)
    }

    /// This package's requirement records (ADR-012 §13.5, ADR-011 E7): one
    /// per claim site, keyed by the site's occurrence key, in the request
    /// order. `fsl-route`'s request builder reads these from the
    /// in-process `CheckedPackage` through `CheckedPackage::graph().
    /// requirements()`.
    pub fn requirements(&self) -> &RequirementMap {
        &self.requirements
    }

    /// The source-free function collection consumed by evaluator code.
    #[must_use]
    pub fn evaluator_functions(&self) -> &filament_checked::model::function::CheckedFunctions {
        &self.evaluator_functions
    }

    /// The source-free dispatch tables read by evaluator code.
    #[must_use]
    pub fn evaluator_dispatch_tables(&self) -> &[filament_checked::model::dispatch::DispatchTable] {
        &self.evaluator_dispatch_tables
    }

    /// One admitted function's own name, checked body and evaluation slot
    /// count, by its index in the package -- the index a checked
    /// `NodeKind::Call` or dispatch candidate names. The accessor
    /// `value::expression`'s evaluator reads where a call runs, so no
    /// per-evaluation function list is built, and `check` never
    /// constructs a layer-5 type (FR-068-AC-3).
    pub fn function_state(&self, index: usize) -> Option<FunctionState<'_>> {
        self.functions.get(index).map(function_state)
    }

    /// One checked function's structural identity by its dispatch-table index.
    pub fn function_identity_at(&self, index: usize) -> Option<filament_exact::NodeKey> {
        self.functions
            .get(index)
            .map(|(_, function)| function.identity.clone())
    }

    /// One admitted function's evaluation-visible state, by its minted
    /// identity -- the accessor
    /// `value::expression`'s `ReferenceEvaluation::evaluate`'s `Value` family
    /// implementation (`value::expression::family`) resolves a checked call
    /// against.
    pub fn function_by_identity(
        &self,
        identity: filament_exact::NodeKey,
    ) -> Option<FunctionState<'_>> {
        self.functions.with_identity(identity).map(function_state)
    }

    /// ADR-015 D-5: the signature of the function callable by name with
    /// structural identity `node`, found among the identities this graph
    /// holds, with its function index in this graph, which the imported
    /// call records so evaluation reads it by [`Self::function_state`].
    /// `None` when no such function is declared.
    pub(crate) fn imported_function(
        &self,
        node: &filament_exact::NodeKey,
    ) -> Option<(usize, &Signature)> {
        let position = *self.functions.by_identity.get(node)?;
        self.functions
            .get(position)
            .map(|(signature, _)| (position, signature))
            .filter(|(_, signature)| signature.callable_by_name)
    }

    /// `name`'s identity and declared parameters, filtered to functions a
    /// plain named call may resolve to (`callable_by_name`) -- the accessor
    /// `value::expression::CheckedPackageEvaluation::call` uses to resolve a
    /// runtime `QualifiedName` lookup and validate its caller's arguments,
    /// without a direct field read (TC-196 D07's bypass: a crate-internal
    /// FR-151 synthesized dispatch candidate is never reachable this way).
    pub fn callable(&self, name: &str) -> Option<CallableFunction<'_>> {
        self.function(name)
            .filter(|(signature, _)| signature.callable_by_name)
            .map(|(signature, function)| CallableFunction {
                identity: function.identity.clone(),
                parameters: &signature.parameters,
                result: &signature.result,
            })
    }

    /// The function callable by name whose minted identity is `identity`
    /// (`callable_by_name` only: a crate-internal FR-151 synthesized dispatch
    /// candidate is never reachable this way, TC-196 D07). The accessor the
    /// evaluation interface's reference adapter admits a callable through
    /// (FR-401).
    pub fn callable_by_identity(
        &self,
        identity: filament_exact::NodeKey,
    ) -> Option<CallableFunction<'_>> {
        self.functions
            .with_identity(identity)
            .filter(|(signature, _)| signature.callable_by_name)
            .map(|(signature, function)| CallableFunction {
                identity: function.identity.clone(),
                parameters: &signature.parameters,
                result: &signature.result,
            })
    }

    /// The scope every declared name resolves against -- the accessor
    /// `value::expression::CheckedPackageEvaluation::evaluate` passes through
    /// to the evaluator.
    pub fn scope(&self) -> &Scope {
        &self.scope
    }

    /// The bounded, source-free scope projection consumed by evaluators.
    #[must_use]
    pub fn evaluator_scope(&self) -> &filament_checked::model::scope::CheckedScopeView {
        &self.evaluator_scope
    }

    /// The checked dispatch tables `scope`'s dispatch operations index into
    /// -- the accessor the evaluator reads directly, alongside `scope`.
    pub fn dispatch_tables(&self) -> &[DispatchTable] {
        &self.dispatch_tables
    }
}

/// FR-096: the sites a protocol's nodes are located at. Each capture binder
/// resolves to the span of its name and its initializer, like the activation
/// guard, to its own expression tree. Each `run` control
/// and the `finish` node resolve to the span of their declared name, and the
/// `finish` constraint's expression tree to its own spans.
fn register_protocol_sites(
    protocol: &fsl_forms::ProtocolDeclarationForm,
    checked: &protocol_clause::CheckedProtocol,
    type_spans: &mut BTreeMap<String, fsl_foundation::Span>,
    site_spans: &mut BTreeMap<String, fsl_forms::ExpressionSpans>,
) {
    use lowering::{protocol_site, ProtocolSite};
    let name = protocol.name.name.as_str();
    if let fsl_forms::ActivationForm::Each {
        when: Some(guard), ..
    } = &protocol.activation
    {
        site_spans.insert(
            protocol_site(name, ProtocolSite::ActivationGuard),
            guard.spans.clone(),
        );
    }
    for capture in &protocol.captures {
        let capture_name = capture.parameter.name.name.as_str();
        type_spans.insert(
            protocol_site(name, ProtocolSite::Capture(capture_name)),
            capture.parameter.name.span,
        );
        site_spans.insert(
            protocol_site(name, ProtocolSite::CaptureInitializer(capture_name)),
            capture.value.spans.clone(),
        );
    }
    for role in &protocol.roles {
        type_spans.insert(
            protocol_site(name, ProtocolSite::Role(&role.name.name)),
            role.name.span,
        );
    }
    for role in &protocol.roles {
        if let Some(fsl_forms::RoleLifetime::Until(until)) = role
            .replicated
            .as_ref()
            .map(|replicated| &replicated.lifetime)
        {
            site_spans.insert(
                protocol_site(name, ProtocolSite::RoleUntil(&role.name.name)),
                until.spans.clone(),
            );
        }
    }
    for channel in &protocol.channels {
        type_spans.insert(
            protocol_site(name, ProtocolSite::Channel(&channel.name.name)),
            channel.span,
        );
        if let fsl_forms::ChannelOrdering::Fifo { key, .. } = &channel.ordering.value {
            site_spans.insert(
                protocol_site(name, ProtocolSite::ChannelKey(&channel.name.name)),
                key.spans.clone(),
            );
        }
    }
    for template in &protocol.compensations {
        let template_name = template.name.name.as_str();
        type_spans.insert(
            protocol_site(name, ProtocolSite::Compensation(template_name)),
            template.name.span,
        );
        for (index, capture) in template.registration_captures.iter().enumerate() {
            site_spans.insert(
                protocol_site(
                    name,
                    ProtocolSite::CompensationBody(template_name, "registration-capture", index),
                ),
                capture.value.spans.clone(),
            );
        }
        site_spans.insert(
            protocol_site(
                name,
                ProtocolSite::CompensationBody(template_name, "trigger-guard", 0),
            ),
            template.guard.spans.clone(),
        );
        for (index, capture) in template.activation_captures.iter().enumerate() {
            site_spans.insert(
                protocol_site(
                    name,
                    ProtocolSite::CompensationBody(template_name, "activation-capture", index),
                ),
                capture.value.spans.clone(),
            );
        }
        site_spans.insert(
            protocol_site(
                name,
                ProtocolSite::CompensationBody(template_name, "retry", 0),
            ),
            template.retry.relation.spans.clone(),
        );
        site_spans.insert(
            protocol_site(
                name,
                ProtocolSite::CompensationBody(template_name, "recovery", 0),
            ),
            template.recover.predicate.spans.clone(),
        );
    }
    for control in &checked.controls.controls {
        if let Some(declaration) = protocol.declarations.get(control.node.0) {
            type_spans.insert(
                protocol_site(name, ProtocolSite::Control(&control.path)),
                declaration.name.span,
            );
            for end in declaration.related.iter().flat_map(|related| &related.ends) {
                if let Some(span) = protocol_slots::decision_span(end) {
                    site_spans.insert(
                        protocol_site(name, ProtocolSite::Related(&control.path, span)),
                        end.spans.clone(),
                    );
                }
            }
        }
    }
    for member in &protocol.members {
        match member {
            fsl_forms::ProtocolMemberForm::Terminal(fsl_forms::TerminalForm::Any { span }) => {
                type_spans.insert(protocol_site(name, ProtocolSite::Terminal), *span);
            }
            fsl_forms::ProtocolMemberForm::Terminal(fsl_forms::TerminalForm::When {
                predicate,
                span,
            }) => {
                type_spans.insert(protocol_site(name, ProtocolSite::Terminal), *span);
                site_spans.insert(
                    protocol_site(name, ProtocolSite::TerminalBody),
                    predicate.spans.clone(),
                );
            }
            fsl_forms::ProtocolMemberForm::Scheduling(_) => {}
        }
    }
    for body in &protocol.bodies {
        if let Some(control) = checked
            .controls
            .control(protocol_clause::ProtocolNodeId(body.owner))
        {
            site_spans.insert(
                protocol_site(name, ProtocolSite::ControlBody(&control.path)),
                body.expression.spans.clone(),
            );
        }
    }
    for (node, entries) in protocol
        .choices
        .iter()
        .map(|choice| {
            (
                choice.declaration,
                choice.visible.iter().collect::<Vec<_>>(),
            )
        })
        .chain(protocol.repeats.iter().map(|repeat| {
            (
                repeat.declaration,
                repeat
                    .visible
                    .iter()
                    .chain([&repeat.guard])
                    .chain(
                        repeat
                            .loop_proof
                            .iter()
                            .flat_map(|proof| [&proof.invariant, &proof.variant]),
                    )
                    .collect(),
            )
        }))
    {
        let Some(control) = checked
            .controls
            .control(protocol_clause::ProtocolNodeId(node))
        else {
            continue;
        };
        for entry in entries {
            if let Some(span) = protocol_slots::decision_span(entry) {
                site_spans.insert(
                    protocol_site(name, ProtocolSite::Decision(&control.path, span)),
                    entry.spans.clone(),
                );
            }
        }
    }
    for choice in &protocol.choices {
        let Some(control) = checked
            .controls
            .control(protocol_clause::ProtocolNodeId(choice.declaration))
        else {
            continue;
        };
        for case in &choice.cases {
            site_spans.insert(
                protocol_site(
                    name,
                    ProtocolSite::CaseGuard(&control.path, &case.name.name),
                ),
                case.guard.spans.clone(),
            );
        }
    }
    let Some((finish, finish_name)) = &checked.finish else {
        return;
    };
    if let Some(declaration) = protocol.declarations.get(finish.0) {
        type_spans.insert(
            protocol_site(name, ProtocolSite::Finish(finish_name)),
            declaration.name.span,
        );
    }
    if let Some(body) = protocol.bodies.iter().find(|body| body.owner == finish.0) {
        site_spans.insert(
            protocol_site(name, ProtocolSite::FinishBody(finish_name)),
            body.expression.spans.clone(),
        );
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use filament_exact::{Origin, Role};
    use ix_trace_rs::trace;

    use super::*;

    /// Population metadata added by the canonical vocabulary integration
    /// joins the same table as other retained collections without dropping
    /// either declaration, any key segment, or either mapped entry.
    /// Provenance: QSL-1358, QSL-381; retained-field integration regression.
    #[test]
    fn protocol_population_types_debug_joins_the_shared_node_table() {
        use filament_exact::{NodeKey, PathSegment};
        let mut graph = depth_forms::declarations(depth_forms::Form::Add, 2)
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::check::test_support::ZeroRewardEvaluator,
            )
            .unwrap();
        let leaf = NodeKey::new(
            "population_scope",
            vec![PathSegment::Text("population_leaf".into())],
            0,
        )
        .unwrap();
        let mut root = leaf.clone();
        for ordinal in 0..1_000 {
            root = NodeKey::new(
                "population_scope",
                vec![
                    PathSegment::Text("population_operand".into()),
                    PathSegment::Node(root),
                ],
                ordinal,
            )
            .unwrap();
        }
        let first = filament_checked::key::DeclarationKey::fixture("first_population");
        let second = filament_checked::key::DeclarationKey::fixture("second_population");
        graph
            .protocol_population_types
            .insert(root.clone(), (first.clone(), Vec::new()));
        graph
            .protocol_population_types
            .insert(leaf.clone(), (second.clone(), Vec::new()));
        graph.model_roots.extend([root, leaf]);
        let text = format!("{graph:?}");
        let field = text
            .split("protocol_population_types: ")
            .nth(1)
            .unwrap()
            .split(", model_roots: ")
            .next()
            .unwrap();
        assert!(
            field.starts_with("{#"),
            "population keys use table references: {field}"
        );
        assert!(field.contains(&format!("{first:?}")));
        assert!(field.contains(&format!("{second:?}")));
        assert!(
            !field.contains("NodeKey("),
            "no nested identity is repeated in the map: {field}"
        );
        assert_eq!(text.matches("population_scope:[").count(), 1_001);
        assert_eq!(text.matches("\"population_leaf\"").count(), 1);
    }

    /// QSL-821: `type_admission` and `pending_refusal` keep the reached
    /// ceiling, so the refinement classifier can name it; a failure that is
    /// no ceiling keeps none.
    #[test]
    fn a_type_admission_ceiling_keeps_its_limit() {
        use filament_semantic_value::declaration::{
            EnvironmentFailure, EnvironmentLimit, EnvironmentLimitKind, PendingFieldFailure,
            StorageRequest, StorageUnit,
        };
        let ceiling = || EnvironmentLimit::new(EnvironmentLimitKind::AncestorSteps, 5, 6);
        let expected = Some(Box::new(fsl_foundation::diagnostic::LimitExceeded::new(
            fsl_foundation::Setting::EnvironmentAncestorSteps,
            5,
            6,
        )));

        let CheckCause::TypeAdmission { code, limit, .. } =
            type_admission(EnvironmentFailure::Limit(ceiling()))
        else {
            panic!("expected a type admission cause");
        };
        assert_eq!(code, fsl_foundation::Code::StageLimitExceeded);
        assert_eq!(limit, expected);

        let CheckCause::TypeAdmission { limit, .. } =
            pending_refusal(PendingFieldFailure::Limit(ceiling()))
        else {
            panic!("expected a type admission cause");
        };
        assert_eq!(limit, expected);

        let CheckCause::TypeAdmission { limit, .. } = type_admission(
            EnvironmentFailure::Allocation(StorageRequest::new(8, StorageUnit::Bytes)),
        ) else {
            panic!("expected a type admission cause");
        };
        assert_eq!(limit, None);
    }

    fn declarations(functions: Vec<FunctionDeclaration>) -> PackageDeclarations {
        PackageDeclarations {
            functions,
            ..PackageDeclarations::new(
                family::fixtures::fixture_source(),
                "test-package",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        }
    }

    /// PR #300 review finding 1: a real composite declaration in
    /// `PackageDeclarations.types` becomes a real `CheckedTypeNode`,
    /// convertible through C-26, not only in `identity`'s own
    /// hand-constructed unit tests.
    ///
    /// FR-092-AC-12: the checked type node's id is the record's FR-092 node
    /// key, the key of its semantic-graph node, not the handle the caller
    /// passed to `CompositeDeclaration::new`.
    #[trace("TC-259", "FR-088-AC-7")]
    #[test]
    fn composite_declaration_becomes_a_real_checked_type_node() {
        use filament_exact::{NodeKey, Presence};
        use filament_semantic_value::declaration::FieldDeclaration;
        use filament_semantic_value::declaration::{
            CompositeDeclaration, CompositeShape, TypeEnvironment,
        };

        let field = FieldDeclaration::new("flag", ValueType::Boolean, Presence::Required);
        let key = NodeKey::new(
            "test-package".to_owned(),
            vec![filament_exact::PathSegment::Text(
                "Flagged-handle".to_owned(),
            )],
            0,
        )
        .unwrap();
        let composite =
            CompositeDeclaration::new(key.clone(), "Flagged", CompositeShape::Record(vec![field]));
        let types = TypeEnvironment::new([composite], []).expect("one record admits cleanly");
        let graph = PackageDeclarations {
            types,
            ..PackageDeclarations::new(
                family::fixtures::fixture_source(),
                "test-package",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("one record declaration checks cleanly");

        let nodes: Vec<&CheckedTypeNode> = graph.checked_type_nodes().collect();
        assert_eq!(nodes.len(), 1, "exactly the one declared composite");
        let node = nodes[0].node();
        assert_ne!(node, key, "the caller's handle is not a node id");
        let declared = graph
            .semantic_graph()
            .node(node.clone())
            .expect("the checked type node's id is a graph node's key");
        assert_eq!(
            declared.declaration().map(|name| name[0].as_str()),
            Some("Flagged")
        );
        assert_eq!(graph.checked_type_node(node), Some(nodes[0]));
        assert!(graph.checked_type_node(key.clone()).is_none());
        assert_eq!(
            to_kernel_value_type(nodes[0]),
            filament_exact::ValueType::Composite(key)
        );
    }

    /// PR #300 review round 2 (HIGH-2): a package-qualified declared name
    /// (`"P::R"`, the FR-143 R-03 fixture convention, `tests/it/
    /// composite_values.rs`) gets a real checked type node -- the prior
    /// code silently dropped any composite whose declared name was not
    /// itself a single valid `Identifier` (no refusal, no diagnostic,
    /// `check()` still returning `Ok`, review round 2's own probe: "0
    /// checked type nodes, check returns Ok, no refusal or diagnostic").
    /// The node id is the record's FR-092 key (FR-092-AC-12), whose
    /// `declaration` carries the qualified name's segments.
    #[trace("TC-252", "FR-088-AC-9")]
    #[test]
    fn composite_type_node_for_a_qualified_declared_name() {
        use filament_exact::{NodeKey, Presence};
        use filament_semantic_value::declaration::FieldDeclaration;
        use filament_semantic_value::declaration::{
            CompositeDeclaration, CompositeShape, TypeEnvironment,
        };

        let field = FieldDeclaration::new("flag", ValueType::Boolean, Presence::Required);
        let key = NodeKey::new(
            "test-package".to_owned(),
            vec![filament_exact::PathSegment::Text("P::R-handle".to_owned())],
            0,
        )
        .unwrap();
        let composite =
            CompositeDeclaration::new(key.clone(), "P::R", CompositeShape::Record(vec![field]));
        let types = TypeEnvironment::new([composite], []).expect("one record admits cleanly");
        let graph = PackageDeclarations {
            types,
            ..PackageDeclarations::new(
                family::fixtures::fixture_source(),
                "test-package",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("a package-qualified declared name checks cleanly");

        let nodes: Vec<&CheckedTypeNode> = graph.checked_type_nodes().collect();
        assert_eq!(
            nodes.len(),
            1,
            "a package-qualified declared name must still get a checked type node"
        );
        assert_ne!(nodes[0].node(), key);
        let declared = graph
            .semantic_graph()
            .node(nodes[0].node())
            .expect("the checked type node's id is a graph node's key");
        let name: Vec<&str> = declared
            .declaration()
            .unwrap_or_default()
            .iter()
            .map(|segment| segment.as_str())
            .collect();
        assert_eq!(name, ["P", "R"]);
    }

    /// PR #300 review round 2 (HIGH-1, L10): the enum/Sum companion to
    /// `composite_declaration_becomes_a_real_checked_type_node` above --
    /// round 1's own review named this as a real gap ("no real-`check()`
    /// test for the enum/Sum path"). A real `AdmittedEnumDeclaration`, admitted the
    /// same way `fsl-eval/tests/it/collection_algebra.rs`'s own fixtures build one,
    /// becomes a real `CheckedTypeNode::Sum` whose own node id is exactly
    /// `AdmittedEnumDeclaration::key()` -- the same identity `Typer::type_named`
    /// and every `EnumValue::declaration()` already resolve a reference
    /// against (FR-088-AC-7 step 4) -- and whose `VariantId`s are minted
    /// from that same key, never a second, parallel one (FR-088-AC-10).
    #[trace("TC-259", "FR-088-AC-7")]
    #[trace("TC-1339", "FR-534-AC-1")]
    #[test]
    fn enum_declaration_becomes_a_real_checked_type_node() {
        use crate::value::enumeration::{
            AdmittedEnumDeclaration, EnumDeclarationPreimage, EnumMemberPreimage,
        };
        use crate::value::semantic_node::{NodeOwner, OwnerSelection, OwnerSubject};
        use filament_exact::{NodeKey, PathSegment};
        use serde_json::json;

        let owners = OwnerSelection::new([NodeOwner::Definition(OwnerSubject::new(
            "agent-ix",
            "example-model",
            "example-model",
        ))]);
        let declaration_json = json!({
            "version": "filament.enum-declaration-node/v1",
            "owner": {"kind": "definition", "authority": "agent-ix", "identity": "example-model", "package_name": "example-model"},
            "qualified_declaration": ["Example", "Status"],
            "ordered": false,
            "members": ["Active", "Closed"],
        });
        let declaration_preimage = EnumDeclarationPreimage::from_json(declaration_json).unwrap();
        let declaration_key = NodeKey::new(
            "example-model".to_owned(),
            vec![
                PathSegment::Text("Example".to_owned()),
                PathSegment::Text("Status".to_owned()),
            ],
            0,
        )
        .unwrap();
        let declaration =
            AdmittedEnumDeclaration::admit(declaration_preimage, declaration_key.clone(), &owners)
                .unwrap();

        let members = ["Active", "Closed"]
            .into_iter()
            .map(|case| {
                let member_preimage = EnumMemberPreimage::new(declaration.key(), case).unwrap();
                let member_key = NodeKey::new(
                    "example-model".to_owned(),
                    vec![
                        PathSegment::Text("Example".to_owned()),
                        PathSegment::Text("Status".to_owned()),
                        PathSegment::Text(case.to_owned()),
                    ],
                    0,
                )
                .unwrap();
                declaration
                    .admit_member(&member_preimage, member_key)
                    .unwrap()
            })
            .collect();

        let enums = vec![EnumBinding {
            name: "Status".to_owned(),
            declaration,
            members,
        }];
        let graph = PackageDeclarations {
            enums,
            ..PackageDeclarations::new(
                family::fixtures::fixture_source(),
                "test-package",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("one enum declaration checks cleanly");

        let mut checked_nodes = 0;
        let typer = Typer::new(
            &graph.scope,
            &graph.functions.signatures,
            CheckingLimits::default(),
            &mut checked_nodes,
            fsl_forms::ClauseKind::Body,
        );
        let declared = ValueType::Enum(graph.scope.enums()[0].shape());
        assert_eq!(
            typer.check_declared_type(
                &declared,
                &filament_semantic_value::location::ExpressionLocation::at(
                    filament_semantic_value::location::ExpressionOwner::Expression,
                    &[1, 3]
                )
            ),
            Ok(())
        );

        let nodes: Vec<&CheckedTypeNode> = graph.checked_type_nodes().collect();
        assert_eq!(nodes.len(), 1, "exactly the one declared enum");
        assert_eq!(
            nodes[0].node(),
            declaration_key,
            "the checked type node's id must be the declaration's own existing key"
        );
        assert_eq!(
            graph.checked_type_node(declaration_key.clone()),
            Some(nodes[0])
        );

        let filament_exact::ValueType::Enum(ref shape) = to_kernel_value_type(nodes[0]) else {
            panic!("the sum form must convert to ValueType::Enum");
        };
        for case in ["Active", "Closed"] {
            assert!(shape.contains(
                &crate::value::enumeration::mint_variant_id(declaration_key.clone(), case).unwrap()
            ));
        }
    }

    /// PR #300 review finding 7: TC-249's own identity/occurrence-key
    /// mechanism, demonstrated through a real `check()` run rather than
    /// only a hand-built `OccurrenceMap` (`identity`'s own unit test keeps
    /// that mechanism coverage; this is the real-checker, adverse
    /// companion FR-088-AC-3 also names). This crate has no `claim`/
    /// `temporal`/`protocol` clause syntax yet (FR-088-CON-1 scopes clause
    /// identity to the identity/occurrence-key mechanism only, not the
    /// syntax that would produce one), so the closest real,
    /// checker-produced case of "one identity, two distinct occurrences"
    /// is two calls to the same function with the same arguments: the
    /// FR-093 call node's key hashes the callee's key and the arguments
    /// alone, never a resolved index or the caller's own identity, so both
    /// call sites share one node -- the same
    /// "structurally identical content shares one id" premise ADR-013 O-04
    /// states for clause identity -- while `check`'s own `OccurrenceMap`
    /// still gives each call site its own (role, ordinal), exactly O-07's
    /// shape.
    #[trace("TC-249", "FR-088-AC-3")]
    #[test]
    fn call_occurrences_of_the_same_callee_share_an_identity_and_disambiguate_by_occurrence_key() {
        fn literal_function(name: &str, body: Expression) -> FunctionDeclaration {
            FunctionDeclaration::new(
                name,
                Vec::new(),
                fsl_forms::TypeForm::builtin(
                    fsl_forms::BuiltinType::Boolean,
                    fsl_foundation::Span { start: 0, end: 0 },
                ),
                None,
                body,
            )
        }
        let call_helper = || Expression::call("helper".to_owned(), Vec::new());
        let graph = declarations(vec![
            literal_function("helper", Expression::boolean(true)),
            literal_function("caller_one", call_helper()),
            literal_function("caller_two", call_helper()),
        ])
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("two callers of one no-argument function check cleanly");

        // Steps 2-3: both call sites mint the same identity, but distinct
        // occurrence keys.
        let call_identity = graph
            .semantic_graph()
            .nodes()
            .find(|node| node.semantic_form() == "call")
            .map(SemanticNode::key)
            .expect("the call node was lowered");
        assert_eq!(
            graph
                .semantic_graph()
                .nodes()
                .filter(|node| node.semantic_form() == "call")
                .count(),
            1,
            "both call sites lower to one node"
        );
        let first = Origin::new(Role::new("expression"), 0);
        let second = Origin::new(Role::new("expression"), 1);
        let first_location = graph
            .occurrence(call_identity.clone(), &first)
            .expect("the first call site was recorded")
            .clone();
        let second_location = graph
            .occurrence(call_identity.clone(), &second)
            .expect("the second call site was recorded")
            .clone();

        // Step 4: (identity, occurrence key) disambiguates what identity
        // alone cannot; a third, never-recorded ordinal resolves to
        // nothing rather than aliasing an existing occurrence.
        assert_ne!(
            first_location, second_location,
            "two distinct source occurrences must not collapse to one location"
        );
        let third = Origin::new(Role::new("expression"), 2);
        assert_eq!(graph.occurrence(call_identity.clone(), &third), None);

        // Step 5 (adverse, R-05): renaming both callers changes their
        // *diagnostic* location text (each `Location` names its own
        // enclosing function, exactly as a diagnostic pointer should), but
        // leaves the shared call *identity* and both *occurrence keys*
        // (role, ordinal) unchanged -- display/diagnostic text is never
        // load-bearing for identity or the occurrence key that
        // disambiguates it, only for where a human-readable message points.
        let renamed = declarations(vec![
            literal_function("helper", Expression::boolean(true)),
            literal_function("renamed_caller_one", call_helper()),
            literal_function("renamed_caller_two", call_helper()),
        ])
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("renaming the callers changes no checking outcome");
        assert!(
            renamed.occurrence(call_identity.clone(), &first).is_some(),
            "the same call identity and first occurrence key still resolve after renaming"
        );
        assert!(
            renamed.occurrence(call_identity.clone(), &second).is_some(),
            "the same call identity and second occurrence key still resolve after renaming"
        );
        assert_ne!(
            renamed.occurrence(call_identity, &first),
            Some(&first_location),
            "the diagnostic location's own embedded function name is expected to change"
        );
    }

    /// ADR-013 O-07 (FR-322): every node of a checked package's semantic
    /// graph has at least one source occurrence. A function with a
    /// parameter, a call and a conditional lowers type, parameter,
    /// expression and function nodes, and each is recorded.
    #[trace("TC-420", "FR-095-AC-1")]
    #[test]
    fn every_lowered_node_has_a_source_occurrence() {
        let boolean = || {
            fsl_forms::TypeForm::builtin(
                fsl_forms::BuiltinType::Boolean,
                fsl_foundation::Span { start: 0, end: 0 },
            )
        };
        let graph = declarations(vec![
            FunctionDeclaration::new(
                "helper",
                vec![("flag".to_owned(), boolean())],
                boolean(),
                None,
                Expression::name("flag".to_owned()),
            ),
            FunctionDeclaration::new(
                "caller",
                Vec::new(),
                boolean(),
                None,
                Expression::if_then_else(
                    Expression::boolean(true),
                    Expression::call("helper".to_owned(), vec![Expression::boolean(false)]),
                    Expression::boolean(false),
                ),
            ),
        ])
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("a caller of a one-parameter function checks");
        let mut nodes = 0;
        for node in graph.semantic_graph().nodes() {
            nodes += 1;
            assert!(
                graph.occurrences.has(node.key()),
                "node {} ({}) has no source occurrence",
                node.key(),
                node.semantic_form()
            );
        }
        assert!(nodes >= 5, "only {nodes} nodes lowered");
    }

    /// A resolved-signature entry keyed past `functions` stands in for no
    /// declaration, and is refused rather than ignored.
    #[test]
    fn an_out_of_range_resolved_signature_is_refused() {
        let mut resolved_signatures = check::ResolvedSignatures::default();
        resolved_signatures.insert(0, (Vec::new(), ValueType::Boolean));
        let refusals = PackageDeclarations {
            resolved_signatures,
            ..PackageDeclarations::new(
                family::fixtures::fixture_source(),
                "test-package",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("index 0 names no function");
        assert!(matches!(
            refusals.as_slice(),
            [SemanticCheckRefusal { cause, .. }] if matches!(
                cause.as_ref(),
                CheckCause::InvalidDispatchDeclaration(box_detail) if matches!(
                    **box_detail,
                InvalidDispatchDeclaration::ResolvedSignatureOutOfRange { index: 0 }
                )
            )
        ));
    }
}

/// FR-401-AC-3: `WrongSnapshotCause` lives in `filament-semantic-value`, and
/// `check` leaves no name for it.
///
/// ```compile_fail,E0432
/// use fsl_semantics::check::WrongSnapshotCause;
/// ```
///
/// A positive control: the surviving `CheckCause` still imports cleanly, so
/// the failure above is the removed name, not a broken module path.
///
/// ```
/// use fsl_semantics::check::CheckCause;
/// fn _use(_: Option<CheckCause>) {}
/// ```
#[cfg(doctest)]
use ix_trace_rs::trace;

#[cfg(doctest)]
#[trace("FR-401-AC-3")]
struct Fr401Ac3Doctests;
