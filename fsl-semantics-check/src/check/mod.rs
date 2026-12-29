// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-011 §7.3 M-5 (FR-068): the layer-3 checking half of what was
//! `value::expression`. This module owns name resolution, typing, static
//! definedness and termination checking, and the checked-output types
//! ([`SourceCheckedGraph`], [`ExpressionRecord`]) whose
//! constructors are private here (ADR-011 §4's private-constructor/
//! public-accessor mechanism). The evaluation half -- `evaluate.rs`,
//! `CheckedPackage::call`, `CheckedPackage::evaluate` and the
//! argument-admission logic -- stays at layer 5 in
//! `fsl_eval::value::expression` (a private module, not resolvable as an
//! intra-doc link) (S6a), reaching this module's state only
//! through the accessor methods below, never through a private field: the
//! two modules no longer share private state (US-009).
//!
//! # `SourceCheckedGraph` (S3) versus `CheckedPackage` (S4) (ADR-013 T-1, FR-087,
//! S-3a)
//!
//! This module's own checked-output type is [`SourceCheckedGraph`]: the S3
//! checker's stage output, produced by [`PackageDeclarations::check`].
//! `CheckedPackage` (the S4 in-process link step's output, `SourceCheckedGraph`
//! plus the checked dependency closure) is a *different*, canonical type,
//! defined in the layer-4 crate `fsl-package-base`, not here -- `check` defines
//! no `CheckedPackage` type, method or field, and this crate cannot import
//! the package crates, which depend on it (FR-087-AC-9/TC-256): the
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
use crate::check::node_walk::NodeWalk;
pub use crate::value::node_path;

#[cfg(all(test, not(feature = "test-heavy")))]
mod clock_reference_tests;
#[cfg(test)]
mod document_admission_tests;
#[cfg(all(test, not(feature = "test-heavy")))]
mod model_owned_operation_tests;
#[cfg(all(test, not(feature = "test-heavy")))]
mod model_state_tests;
#[cfg(test)]
#[path = "../value/node_path/tests.rs"]
mod node_path_tests;
#[cfg(all(test, not(feature = "test-heavy")))]
mod refusal_region_tests;
#[cfg(all(test, not(feature = "test-heavy")))]
mod retained_debug_tests;
#[cfg(test)]
pub(crate) mod test_exact;
use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::node::CollectionLoss;
use ix_trace_rs::implements;
mod abstraction;
mod assemble;
mod authoring;
pub use authoring::{
    AuthoringDeclarationIdentity, AuthoringObservation, AuthoringQueryFailure, AuthoringQueryKind,
    AuthoringQueryOutput, CheckedCompletion, CompletionAnswer, HyperBindingSlot, PositionProfile,
    ResolvedDeclarationType,
};
mod call_target;
mod capability;
#[allow(clippy::module_inception)]
mod check;
mod checked_dispatch;
mod claims;
mod clock_order;
mod composition;
mod declaration_copy;
mod dispatch_link;
pub(crate) mod exact_ops;
mod guarantee;
mod induction;
mod numeric_conversion;
mod rust_syntax;
mod scc;
mod type_environment_owner;
pub use abstraction::{
    AbstractionKey, AbstractionRefusal, AuthoredBinding, BindingValueViews,
    CheckedAbstractionRelation, CheckedBinding, CheckedFrameBinding,
    CheckedOperationContractReferences, CheckedOperationPopulation, FrameBinding,
    FrameBindingAdapters, FrameNodes, MalformedEntry, ObjectBinding, ObjectBindingAdapters,
    PopulationBinding, RustField, RustFieldSelector, RustIdentifier, RustMemberName, RustParameter,
    RustPath, RustReceiver, ValueView, ValueViewMember,
};
pub use abstraction::{AbstractionNodeRefusal, AbstractionNodes};
pub use clock_order::{
    clock_part_order, sort_clock_constraints, ClockConstraintOrder, ClockStepOrder, SlotMaximum,
};
pub use composition::{
    strongly_connected_components_bounded, BoundedCompositionGraphRefusal, CheckedComponent,
    CheckedComposition, ClauseRef, ComponentGuaranteeKey, ComponentPackages, ComponentSubject,
    CompositionClauseFacts, CompositionCycle, CompositionGraphErrorCode, CompositionGraphRefusal,
    CompositionGuarantee, CompositionItem, CompositionName, CompositionPremise, CompositionRefusal,
    CompositionSlot, CompositionSlotKey, CompositionSpans, CompositionSupply, ItemPlacement,
    MalformedMember, ReadClause, ReadComponent, ReadComposition, ReadGuaranteeMember, ReadPremise,
    ReadSupply, GUARANTEE_POWERSET_COMPOSITION_PROFILE,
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
pub use induction::{CheckedInduction, InductionName, InductionRefusal};
pub use rust_syntax::{field_defect, identifier_defect, path_defect, PathDefect};
mod facts;
mod family;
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
mod imports;
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) mod imports;
pub(crate) mod ir;
mod key_order;
mod temporal_source;
pub use key_order::{node_keys_within, source_use_text_order, SourceUseKeyOrder};
pub use temporal_source::{
    ContextSourcePreparedCheckRefusal, SourcePreparation, SourcePreparedCheckRefusal,
    SourceUseIdentity,
};
mod layer;
pub(crate) mod lookup;
pub(crate) mod lowering;
mod source_declarations;
mod state_assembly;
pub use lowering::type_invariant_site;
pub use lowering::{protocol_site, write_protocol_site, ProtocolSite, RelatedSide};
pub use source_declarations::{
    source_declarations_from_graph, source_declarations_from_graph_with_composites,
    source_declarations_from_graph_with_composites_located,
};
pub use state_assembly::{StateModelAssembly, StateObjectTypesFailure};
mod extension;
mod fault;
mod footprint_adapter;
mod graph_publish;
mod observations;
pub(crate) use observations::observations_of;

/// Establish and retain the selected population domains once for later model
/// reads. Runtime lookup still chooses domains using its evaluation-time type.
#[implements("FR-104-AC-5", "FR-336-AC-7")]
pub fn retain_model_population_domains(model: &mut fsl_semantics_model::model::state::StateModel) {
    let tables = fsl_semantics_model::model::state::selected_declaration_tables(model);
    let mut package_roots = std::collections::BTreeSet::new();
    let domains = tables
        .iter()
        .filter(|table| package_roots.insert(table.selection.identity.as_str()))
        .flat_map(|table| {
            table
                .population_domains()
                .map(|(ordinal, population, canonical)| {
                    let members = population
                        .member_types
                        .iter()
                        .filter_map(|member| {
                            table.types.iter().find_map(|(identity, declared)| {
                                (declared == member).then(|| identity.clone())
                            })
                        })
                        .collect();
                    (
                        population.key.clone(),
                        members,
                        filament_checked::construct::population_domain(canonical, ordinal, None),
                    )
                })
        })
        .collect();
    model.retain_population_domains(domains);
}
mod hybrid;
mod hybrid_locus;
mod hybrid_synthesis;
mod hyper_clause;
mod node_key;
mod operation_body;
mod operation_clause;
mod operation_facts;
use operation_facts::{operation_body_facts, operation_frame_facts};
pub use operation_facts::{CheckedOperationBody, FrameDeclaredIn, FrameWrite, OperationFrameFact};
mod package_terms;
mod probabilistic;
mod profile;
use crate::model::reward::RewardEvaluator;
mod protocol_clause;
mod protocol_controls;
mod protocol_memory;
mod protocol_obligation;
mod protocol_reference;
mod protocol_relationship;
mod protocol_requirement;
mod protocol_slots;
pub(crate) mod recording_terms;
mod references;
mod refinement;
mod refusal;
mod region;
mod retaining;
use retaining::{CheckRun, ProtocolRefusals, StateClauseRefusals};
mod reward_validation;
pub(crate) mod step_read;
#[cfg(any(test, feature = "test-support"))]
/// Test-only helpers for S3 check fixtures.
pub mod test_support {
    use filament_exact::{Bounds, Integer, StorageBudget, Value};
    use fsl_foundation::stop_record::StopRecord;

    /// Text of a value's `Debug` rendering. `CheckCause` carries no value
    /// equality (its `Debug` is the stack-safe typed-graph rendering), so
    /// tests compare causes through this text.
    #[cfg(all(test, feature = "test-heavy"))]
    pub(crate) fn debug_text<T: std::fmt::Debug + ?Sized>(value: &T) -> String {
        format!("{value:?}")
    }

    use crate::model::reward::{RewardEvaluationFailure, RewardEvaluator};
    use filament_checked::model::probabilistic::CheckedReward;

    /// Test-only signature index used by downstream family contract tests.
    #[derive(Default)]
    pub struct Signatures(super::Signatures);

    impl Signatures {
        pub(crate) fn inner(&self) -> &super::Signatures {
            &self.0
        }
    }

    /// One resolved test signature accepted by [`declarations_for`].
    pub struct Signature(super::Signature);

    impl Signature {
        pub(crate) fn new(signature: super::Signature) -> Self {
            Self(signature)
        }

        pub(crate) fn inner(&self) -> &super::Signature {
            &self.0
        }
    }

    /// Test-only limits for direct family checks.
    pub struct StageLimits(crate::family::FamilyContractStageLimits);

    /// Unbounded stage limits used by direct family contract tests.
    pub fn limits() -> StageLimits {
        StageLimits(super::family::fixtures::limits())
    }

    /// Construct a family context from the test-only state wrappers.
    pub fn check_context<'a, D>(
        declarations: &'a D,
        limits: StageLimits,
        exec: &'a mut TestExec,
        diagnostics: &'a mut crate::family::test_support::DiagnosticSink,
        scopes: &'a mut crate::family::test_support::ScopeStack,
    ) -> crate::family::CheckContext<'a, D> {
        super::family::fixtures::check_context(
            declarations,
            limits.0,
            &mut exec.0,
            diagnostics.inner_mut(),
            scopes.inner_mut(),
        )
    }

    /// The stage context a direct family check runs under: value limits no
    /// fixture reaches.
    pub struct TestExec(super::stage_exec::StageExec);

    impl TestExec {
        /// A context whose value limits no fixture reaches.
        pub fn roomy() -> Self {
            Self(super::stage_exec::StageExec::roomy())
        }

        /// The immutable value limits and cancellation handle.
        pub fn bounds(&self) -> &Bounds {
            self.0.bounds()
        }

        /// The live byte owner of values built under the bounds.
        pub fn storage(&self) -> &StorageBudget {
            self.0.storage()
        }
    }

    /// A `Boolean`-result fixture signature for [`declarations_for`].
    pub fn declaration_signature(name: &str) -> Signature {
        Signature::new(super::family::fixtures::declaration_signature(name))
    }

    /// Build a direct family declaration fixture for downstream tests.
    pub fn declarations_for<'a>(
        scope: &'a super::Scope,
        signatures: &'a Signatures,
        own_signature: &'a Signature,
        dispatch_tables: &'a [filament_checked::model::dispatch::DispatchTable],
        checking_limits: filament_semantic_value::checking::CheckingLimits,
        location: &'a filament_semantic_value::location::ExpressionLocation,
    ) -> super::ValueDeclarations<'a> {
        super::family::fixtures::declarations_for(
            scope,
            signatures.inner(),
            own_signature.inner(),
            dispatch_tables,
            checking_limits,
            location,
        )
    }

    /// A test-only view of one imported package's exported names.
    pub struct ImportedNames<'a>(super::imports::ImportedNames<'a>);

    impl<'a> ImportedNames<'a> {
        /// Build a name index from an admitted import view.
        pub fn of(view: &'a crate::library::ImportView) -> Self {
            Self(super::imports::ImportedNames::of(view))
        }

        /// Resolve one exported name through the admitted view.
        pub fn resolve(&self, name: &str) -> Result<filament_exact::NodeKey, super::CheckCause> {
            self.0.resolve(name)
        }
    }

    /// Explicit test fixture for checker tests that assert no reward value.
    pub struct ZeroRewardEvaluator;

    impl RewardEvaluator for ZeroRewardEvaluator {
        fn evaluate(
            &self,
            _graph: &filament_checked::CheckedGraph,
            _reward: &CheckedReward,
            _arguments: Vec<Value>,
            _bounds: &Bounds,
            _storage: &StorageBudget,
        ) -> Result<Result<Value, RewardEvaluationFailure>, StopRecord> {
            Ok(Ok(Value::Integer(Integer::from(0_i64))))
        }
    }
}

pub(crate) mod node_walk;
mod settings;
pub(crate) mod source_facts;
mod source_model;
mod source_result;
pub(crate) mod stage_exec;
pub use source_model::{
    package_of_source_rows, package_of_source_rows_with_funding, source_identity,
    source_type_node_key, SourceRowField, SourceRowFunding, SourceRowObject, SourceRowOperation,
    SourceRowParameter, SourceRowPopulation,
};
mod finite_domain;
mod graph_facts;
pub use graph_facts::{named_populations, ClaimRef, SourceRefinement};
pub use refinement::history_value_type_is_bounded;
pub use source_facts::history_row_order_key;
mod plan_value;
pub use plan_value::{admit_package_plan, PackagePlanAdmissionFailure};
pub(crate) mod state_clause;
mod state_graph_claim;
mod state_model;
mod step_simulation;
mod sum_case;
mod synthesis;
pub use hybrid_synthesis::{CheckedHybridSynthesis, HybridPlanGoal};
pub use synthesis::{synthesis_domain_converts, CheckedSynthesis, CheckedSynthesisClaim};
mod task_set;
mod temporal_clause;
mod terminal;
mod time_units;
pub use time_units::is_clock_unit_node;
mod timed_model;
pub(crate) use probabilistic::weighting_reward_name;
pub use probabilistic::{
    admit_confidence, claim_application_location, claim_bounded_measure,
    claim_declaration_location, claim_exact_only, claim_exact_only_form, claim_interval_location,
    claim_over_location, claim_reads, claim_reads_clock, claim_reward_read, declaration_location,
    delay_node_key, formula_member_path, package_claim, package_declared_task_operation,
    package_probabilistic_model, package_probabilistic_operation, package_temporal_formula,
    probabilistic_claim_requirements, probabilistic_declaration_location,
    random_parameter_node_key, reward_node_key, timed_form_member_path, weighting_reward,
    workload_model_node_key, workload_node_key, ClaimMemberPath, ClaimNormalForm, ClaimReadFault,
    ClaimReads, ConfidenceFault, DelayFault, FairnessRead, OverBinding, PackageDelay,
    PackageDelayFamily, PackageEachActivation, PackageLiteral, PackageProbabilistic,
    PackageProbabilisticRefusal, PackageProbabilityClaimBody, PackageProbabilityClaimForm,
    PackageRandomParameter, PackageReward, PackageSupport, PackageWeight, PackageWorkload,
    PreconditionSite, ProbabilisticCause, ProbabilisticDeclaration, ProbabilisticFeature,
    QualitativeForm, SchedulerRead, Statement, TimeTypeMismatchReason, WeightOwner,
};
pub use state_model::StateModelRefusal;
pub use sum_case::{mint_union_member_key, ExhaustivenessObligation, SumCaseCause};
pub use task_set::{
    package_schedule_claim, package_task_mode_switch, package_task_release, package_task_set,
    package_task_sets, schedule_claim_occurrence, schedule_claim_requirements, task_fixed_work,
    PackageTask, PackageTaskRefusal, TaskSetDeclaration,
};
#[cfg(any(test, feature = "test-support"))]
pub mod stratum;
mod termination;
pub use refinement::{
    observation, AbstractSide, AbstractStepClass, AbstractStepKind, KeyedCatalogClass,
    KeyedClassCatalog, KeyedFairnessRow, KeyedHistoryRow, KeyedMemoryClass, KeyedObjectRow,
    KeyedPopulationRow, KeyedRefinementRows, KeyedStepRow, KeyedStepTarget, LabelStep, ListDefect,
    ListDefectKind, RefinementCatalogClass, RefinementCatalogNode, RefinementCause,
    RefinementClassCatalog, RefinementDeclaration, RefinementFairness, RefinementFairnessOrigin,
    RefinementRefusal, RefinementStepSource, RefinementSupport, RefinementThreadTarget, RowClass,
    RowObservation, StepLabel, UnsupportedFeature,
};
pub(crate) use refinement::{RefinementDraft, RowDraft, StepTargetDraft};
pub use terminal::{
    terminal_predicate_site, TerminalClauseDeclaration, TerminalClauseKind, TerminalMode,
    TerminalNode, TerminalRefusal,
};
pub(crate) mod type_form;
mod type_invariant;
pub use type_invariant::{TypeInvariantDeclaration, TypeInvariantRefusal};

use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::expression::ExpressionRecord;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::function::FormedUnits;
use filament_checked::model::operation::{
    CheckedOperationFrame, ClauseOperation, OperationSelection,
};
use filament_checked::model::state_clause::CheckedStateClause;
mod formed_units;
pub(crate) use check::NamedScope;
use check::{bind_parameters, reserved_slot_refusal, Typer};
pub(crate) use formed_units::identify_formed_units;
// `Signature` is public only under `test-support`: the layer-5 evaluator's
// tests build the resolved `Signature` `declarations_for` takes as
// `own_signature`; no shipped caller outside `check` names it.
#[cfg(any(test, feature = "test-support"))]
pub(crate) use check::{Signature, Signatures};
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use check::{Signature, Signatures};
use facts::Definedness;
use filament_exact::Identifier;

use crate::family::FamilyContract;
use filament_exact::{Cancel, ValueType};
use filament_semantic_value::node_table::{
    scoped, DebugTable, DebugWith, Maybe, NodeKeyDebug, NodeList, Seq, ValueMap, With,
};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_forms::{ClauseKind, Expression, FunctionDeclaration};
use fsl_foundation::diagnostic::{Locus, StageFailure};
use fsl_foundation::source::provenance::SourceRegion;

pub use lowering::use_capture::{
    SourceUseBudget, SourceUseLocation, SourceUseLocations, SourceUseLocus, SourceUseRefusal,
    SourceUseRefusalCode, SourceUseRoot, SourceUseRoots,
};
use std::fmt;

pub use crate::model::clock_reference::clock_reference_target;
pub use check::Scope;
pub use claims::{
    ClaimSite, PathConditionView, PathGuard, RequirementMap, RequirementRecord, ResultBound,
    SiteGuard, SitePathConditionView, ValueClaim,
};
pub use family::{CheckedDeclaration, ValueDeclarations, ValueFunctionFamily};
pub use lowering::{
    model_root_key, AdmittedModel, DeclaringForm, ForeignView, ModelAdmissionFailure, ModelClause,
    SemanticGraph, SemanticNode, SourceCollection, SourceEnumDeclaration, SourceEnumMember,
};
pub use model_gate::{ModelFamily, ModelGateRefusal, OwnerKind};
pub use node_key::quantity_spelling;
pub use node_key::{
    AbstractionTerm, ExtensionClauseTerm, ExtensionTerm, FrameEntry, ObjectEntry, PopulationEntry,
    RelationshipEntry, StepReadTerm, ValueViewEntry,
};
pub use node_key::{
    AggregateTerm, ApplicationTerm, Binding, BindingValue, BodyTerm, FrameDeletesScoped,
    FrameField, FrameModifies, FrameScope, FrameTerm, GroupMember, GroupTerm, InvalidModelOwner,
    InvalidSourceOwner, LawRole, LeafSegment, LeafTerm, LiteralValue, MemberTerm, ModelOwner,
    NodeKeyRefusal, NodeRef, NodeTag, Operation, OperationLaw, OperationLeaf, OperationMode, Owner,
    SourceOwner, TupleMember, TupleTerm,
};
pub use node_key::{
    ClauseEntry, ComponentEntry, CompositionRule, CompositionTerm, PremiseEntry, SupplyEntry,
};
pub use node_key::{
    EnvironmentEntry, ImplementationGuaranteeTerm, MeasureEntry, ProgressEntry, SuppliesEntry,
};
pub use node_path::BuiltinScalar;
pub use profile::{
    admit_integer_division, admit_integer_division_with, integer_division_role,
    resolve_integer_division, resolve_profiles, temporal_profile_definition,
    temporal_profile_from_identity, ProfileCause, ProfileRefusal,
};

/// Carry a declared node identity from an admitted package name and its
/// explicit, ordered path segments. An opaque IR declaration string is one
/// segment; callers must not split it into inferred scopes.
pub(crate) fn declared_node_key(
    package: &str,
    declared_path: &[String],
    ordinal: u64,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::NodeKey, filament_exact::Stop> {
    let path = node_path::declared_path(declared_path.iter().map(String::as_str), bounds)?;
    node_path::node_key(package, path, ordinal, bounds, storage)
}

/// Mint a producer-selected structural identity under FSpec FR-322's
/// `{package, path, ordinal}` rule. This includes the special clock-binding
/// path and recursion-group members, whose paths are producer-selected.
pub fn structural_node_key(
    package_name: &str,
    path: Vec<filament_exact::PathSegment>,
    ordinal: u64,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::NodeKey, filament_exact::Stop> {
    node_path::node_key(package_name, path, ordinal, bounds, storage)
}

/// The structural identity S3 assigns to the `ordinal`th clock-place
/// template in a package (FSpec FR-322 "Timed-model nodes").
pub(crate) fn clock_place_node_key(
    package_name: &str,
    ordinal: u64,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::NodeKey, filament_exact::Stop> {
    let path = node_path::clock_place_path(bounds)?;
    node_path::node_key(package_name, path, ordinal, bounds, storage)
}

/// The kernel type of `Reference<Clock>` (FR-230-AC-71): filament-exact's
/// clock-place reference, never an object reference.
/// Mint a derived node under FSpec FR-322's non-group path rule:
/// `[node_tag, semantic_form, ...operands]` in the containing package.
/// Recursion-group members use their producer-chosen path instead.
pub fn derived_node_key(
    package_name: &str,
    node_tag: NodeTag,
    semantic_form: &str,
    operands: Vec<filament_exact::PathSegment>,
    ordinal: u64,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::NodeKey, filament_exact::Stop> {
    let path = node_path::derived_path(node_tag.as_str(), semantic_form, operands, bounds)?;
    node_path::node_key(package_name, path, ordinal, bounds, storage)
}

/// The structural key of the built-in `scalar` type (FSpec FR-322), ordinal 0.
pub fn builtin_scalar_type_key(
    package_name: &str,
    scalar: BuiltinScalar,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::NodeKey, filament_exact::Stop> {
    let path = node_path::builtin_scalar_path(scalar, bounds)?;
    node_path::node_key(package_name, path, 0, bounds, storage)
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
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::NodeKey, filament_exact::Stop> {
    builtin_scalar_type_key(package_name, BuiltinScalar::Rational, bounds, storage)
}

/// The structural key of FSpec's built-in Integer scalar type (FSpec FR-322): the
/// symbolic element selector of a `clock_place` slot step (FSpec FR-322
/// "Timed-model nodes") references it.
pub fn builtin_integer_type_key(
    package_name: &str,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::NodeKey, filament_exact::Stop> {
    builtin_scalar_type_key(package_name, BuiltinScalar::Integer, bounds, storage)
}

/// The structural key of FSpec's built-in Boolean scalar type (FSpec FR-322): the
/// result bound of a task-set claim's requirement record (FSL FR-246-AC-4),
/// whose claim node sits beside the semantic graph.
pub fn builtin_boolean_type_key(
    package_name: &str,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::NodeKey, filament_exact::Stop> {
    builtin_scalar_type_key(package_name, BuiltinScalar::Boolean, bounds, storage)
}

/// The structural key of the built-in String scalar type. A requirement
/// record's occurrence role is a `String` literal of this type.
pub fn builtin_string_type_key(
    package_name: &str,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::NodeKey, filament_exact::Stop> {
    builtin_scalar_type_key(package_name, BuiltinScalar::String, bounds, storage)
}

/// The structural key of FSpec's built-in Text scalar type (FSpec FR-322).
/// Timed source metadata uses this primitive even when no source expression
/// already caused its scalar node to enter the checked graph.
pub fn builtin_text_type_key(
    package_name: &str,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::NodeKey, filament_exact::Stop> {
    builtin_scalar_type_key(package_name, BuiltinScalar::Text, bounds, storage)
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
// `check_context` is a test-support view of
// a `pub(crate)` item (`CheckContext::new`), so
// the layer-5 evaluator's tests reach them without widening the items.
#[cfg(any(test, feature = "test-support"))]
pub use family::fixtures::{
    admitted_source, declaration, empty_scope, fixture_source, json_depth, received_kernel_causes,
    root_location, scope_with,
};
pub use ir::{
    EqualityConversionEdgeIdentity, EqualityDimensionIdentity, EqualityDimensionRole,
    EqualityDimensionTermIdentity, EqualityOperandTypeFact, EqualityOperandTypeIdentity,
    EqualityProducerData, EqualityProducerIdentity, EqualityUnitIdentityFact,
    EqualityUnitOperandRole, EqualityUnitTypeFact,
};

pub use assemble::admit_with_original_union_keys;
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
    capability_applies_to_declaration, capability_family_label, capability_from_wire,
    capability_wire, NegotiationCause, NegotiationOutcome, UnknownCapabilityLabel,
    ALL_CAPABILITIES,
};
pub use check::{
    DecimalLiteralLimits, EnumBinding, ModelRecords, PackageDeclarations, ResolvedSignatures,
    VariantCaseDeclaration, VariantTypeDeclaration,
};
#[cfg(any(test, feature = "test-support"))]
pub use checked_dispatch::checked_dispatch_selected_operation;
pub use checked_dispatch::{
    checked_dispatch_operation, object_type_supertypes, DispatchBridgeRefusal, DispatchRoot,
    MissingClauseField, OperationClauses,
};
use filament_checked::model::operation_clause::CheckedOperationClause;
use filament_checked::model::population::{CheckedPopulationBound, PopulationDomain};
use filament_checked::model::type_node::CheckedTypeNode;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
pub use operation_body::OperationBodyDeclaration;
pub use operation_clause::{operation_clause_origin, OperationClauseDeclaration};
pub use region::DeclarationRegions;
pub use settings::{
    checking_bounds, environment_bounds, set_checking_bound, set_environment_bound,
};
pub use state_clause::{
    state_clause_named_reads, AttemptDeclaration, ProtocolClauseFamily, StateClauseDeclaration,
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
#[cfg(any(test, feature = "test-support"))]
pub use hyper_clause::CheckedHyper;
pub use hyper_clause::{
    classify_package_hyper_facts, has_existential_match, has_universal_match, hyper_universals,
    hyper_unsupported_reason, package_argument_read, package_hyper_clause, relation_code_claim,
    CheckedFiniteHyperClause, CheckedFiniteTraceQuantifier, HyperCause, HyperDeclaration,
    HyperDeclarations, MatchPart, OperationContractClaim, PackageAlignSkip, PackageHyperForm,
    PackageHyperParameter, PackageHyperQuantifier, PackageMatchConjunct,
};
pub use identity::{to_kernel_value_type, CheckedClauseKind, InvalidSumVariants};
pub use ir::DispatchProducerDecision;
pub use model_conformance::ModelConformanceFailure;
pub use navigation::{EndDeclaration, RelationshipDeclaration, Relationships};
pub use profile::AssuranceProfile;

/// Convert a checker-owned protocol control identity to the checked-term
/// identity used by package projection.
#[must_use]
#[implements("FR-400-AC-3")]
pub fn checked_protocol_node_id(
    node: ProtocolNodeId,
) -> filament_checked::model::protocol::ProtocolNodeId {
    filament_checked::model::protocol::ProtocolNodeId::new(node.index())
}

pub use protocol_obligation::{ObligationCause, ObligationOwner, ObligationStage, ReadClass};
pub use refusal::{
    imported_source_location, AliasKind, AmbiguousMember, AmbiguousQualified, ArmFault, ChannelEnd,
    CheckCause, CheckingLimitKind, CheckingStage, ClockSelectionFault, DispatchFunctionRole,
    DispatchLinkCause, DispatchSubtypeFailure, Edge, ExcludedClauseForm, ExecutionPointRefusal,
    Hollow, IdentityForm, IdentityNode, IdentityObserving, InvalidDispatchDeclaration, JoinFault,
    KeyFault, MeasureObligation, MemberCandidate, NavigationBound, Obligation, ObservationReason,
    OperandText, PlanParameterOrigin, ProtocolAnchorCause, ProtocolCheckRefusal, ProtocolConstruct,
    ProtocolReferenceCause, ProvedInterval, QualifiedCandidate, RefusedProtocolDependency,
    RelatedEnd, ReservedSlotName, RetainedCheckRefusal, SemanticCheckRefusal, ShadowedDeclaration,
    SlotKind, SlotTag, StageLimitCause, StateGraphCause, TaskSetDefect, TaskTimeMember,
    TemporalCause, TimeUnitCause, TimedConstruct, TimedOmission, UnwrittenTimedMember,
};
pub use state_graph_claim::{
    node_predicates, package_state_graph_claim, state_graph_predicate_site,
    state_graph_requirements, PackageStateGraphForm, PackageStateGraphKind, PackageStatePredicate,
    StateGraphDeclaration,
};
pub(crate) use temporal_clause::aggregate_spelling;
#[cfg(any(test, feature = "test-support"))]
pub use temporal_clause::check_clauses;

pub use fsl_forms::AggregateComparison;
pub use lowering::{
    clock_field_member_type, collection_kind, source_object_owner_chain, PlaceRow,
    SelectedModelUnion, SelectedModelUnionCase, SelectedModelUnionPayload, SourceClockEntry,
    SourceClockMembers,
};
pub use package_terms::{
    package_aggregate, package_atom_slot, package_clause_operation, package_clock_collection_shape,
    package_clocked_probabilistic_predicate, package_copy_generator, package_copy_group,
    package_duration_window, package_fraction_measure, package_predicate_node,
    package_probabilistic_predicate, package_protocol_fairness,
};
pub use temporal_clause::{
    bare_always_holds, claim_domain_kinds, claim_requirements, claim_requirements_over, duration_window_model_nodes,
    duration_window_units, fsl_population, interval_key, model_time_binding, package_clause,
    package_model_time_clause, package_run_clause, position_counting_operator, reads_at_activation,
    timed_interval_key, CheckedOperator, ClauseCheck, ClockUnitSelection, ModelTimeSource,
    TemporalDeclaration, TemporalDeclarations, TemporalSelection, TemporalTraceFamily,
    TimeNominalForm, TimeNominalNode, TimeNominalOrigin, DEFAULT_CLOCK_ROLE,
};
pub use temporal_clause::{
    PackageClauseForm, PackageClauseRefusal, PackageFairnessMember, PackageFormulaNode,
    PackagePropertyRefusal,
};
pub(crate) use timed_model::guard_covered;
pub use timed_model::{
    invariant_site, package_alternative, package_clock_element_binding, package_constraint,
    package_family_part, package_guard, package_invariant, package_parameter_constraint,
    package_parameter_reset, package_part, package_predicate, package_reset, package_resets,
    package_urgency_operation, package_urgency_when, timed_by, written_of_pre_state,
    AlternativeEntry, ClockConstraintDraft, ClockFieldDraft, ConstraintEntry, ConstraintNodes,
    ConstraintTargetNodes, GuardEntry, GuardNodes, InvariantEntry, InvariantNodes, PartEntry,
    PartNodes, PredicateEntry, ResetEntry, ResetNodes, ResetTargetNodes, ResetsEntry,
    TimedClauseNodes, TimedModelDraft, TimedSite,
};

/// The signature and identity index of a checked package's functions, whose
/// bodies are the checked graph's, in the same order.
struct FunctionIndex {
    /// Each function's signature, indexed by name once.
    signatures: Signatures,
    /// Each identity's first position, so a by-identity lookup is a map
    /// lookup, not a scan.
    by_identity: BTreeMap<filament_exact::NodeKey, usize>,
}

impl DebugWith for FunctionIndex {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            signatures,
            by_identity,
        } = self;
        f.debug_struct("FunctionIndex")
            .field("signatures", &signatures)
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

/// Every checked function with its signature, index-aligned by construction:
/// [`Self::new`] is the only way in, and it splits one list of
/// pairs, so a position names the same function in both halves.
struct CheckedFunctions {
    /// Each function's signature, indexed by name once.
    signatures: Signatures,
    /// The provider's checked functions, in the signatures' order.
    checked: filament_checked::model::function::CheckedFunctions,
    /// Each identity's first position, so a by-identity lookup is a map
    /// lookup, not a scan.
    by_identity: BTreeMap<filament_exact::NodeKey, usize>,
}

/// One checked function, joined to its signature: the provider's record
/// (FR-400) for the signature's name, parameters, result and call rules,
/// its types copied under `bounds` and `storage`.
fn checked_function(
    signature: &Signature,
    identity: filament_exact::NodeKey,
    body: filament_checked::CheckedBody,
    slots: usize,
    formed_units: FormedUnits,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_checked::model::function::CheckedFunction, filament_exact::Stop> {
    let importable = signature
        .parameters
        .iter()
        .map(|(_, parameter)| parameter)
        .chain([&signature.result])
        .all(family::is_package_independent);
    let Signature {
        name,
        parameters,
        result,
        callable_by_name,
    } = signature.checked_copy(bounds, storage)?;
    Ok(filament_checked::construct::checked_function(
        identity,
        name,
        parameters,
        result,
        body,
        slots,
        formed_units,
        callable_by_name,
        importable,
    ))
}

impl CheckedFunctions {
    fn new(
        functions: Vec<(
            Signature,
            filament_checked::model::function::CheckedFunction,
        )>,
    ) -> Self {
        let mut by_identity = BTreeMap::new();
        for (position, (_, function)) in functions.iter().enumerate() {
            by_identity
                .entry(function.identity().clone())
                .or_insert(position);
        }
        let (signatures, checked): (Vec<_>, Vec<_>) = functions.into_iter().unzip();
        Self {
            signatures: Signatures::new(signatures),
            checked: filament_checked::construct::checked_functions(checked),
            by_identity,
        }
    }

    fn get(
        &self,
        index: usize,
    ) -> Option<(
        &Signature,
        &filament_checked::model::function::CheckedFunction,
    )> {
        Some((
            self.signatures.as_slice().get(index)?,
            self.checked.functions().get(index)?,
        ))
    }

    /// The record's index and the checked graph's functions.
    fn publish(
        self,
    ) -> (
        FunctionIndex,
        filament_checked::model::function::CheckedFunctions,
    ) {
        (
            FunctionIndex {
                signatures: self.signatures,
                by_identity: self.by_identity,
            },
            self.checked,
        )
    }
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
/// `SourceCheckedGraph` by any path other than [`PackageDeclarations::check`] --
/// in particular, not by naming this struct's private fields directly from
/// outside `check`:
/// ```compile_fail,E0451
/// use fsl_semantics_check::check::SourceCheckedGraph;
/// let forged = SourceCheckedGraph { checked: todo!() };
/// ```
/// Its pair must compile, so a rename or a move of the FSL graph breaks
/// the build rather than making the block above fail for another reason
/// (stable rustdoc does not check the error code):
/// ```no_run
/// use fsl_semantics_check::check::SourceCheckedGraph;
/// fn holds(graph: SourceCheckedGraph) -> SourceCheckedGraph {
///     graph
/// }
/// ```
///
/// filament:canonical
pub struct SourceCheckedGraph {
    use_captures: std::sync::Arc<lowering::use_capture::Captures>,
    /// FR-400: the evaluation-visible content of this check, shared with
    /// every clone of this record and with each importer's scope view.
    checked: std::sync::Arc<filament_checked::CheckedGraph>,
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
    scope: Scope,
    /// Every compound unit retained from this check stage for later checked
    /// subexpression evaluation and standalone clause checking.
    evaluation_units: filament_exact::StorageBox<FormedUnits>,
    /// Each checked function's signature and identity index; the bodies are
    /// the checked graph's.
    functions: std::sync::Arc<FunctionIndex>,
    /// FR-062-AC-2/FR-065-AC-3: the occurrence-keyed source map (identity,
    /// role, ordinal) -> source [`Location`], for every function
    /// declaration and function-application occurrence this package
    /// checked.
    occurrences: family::DeclarationOccurrences<Location>,
    parameter_spans:
        BTreeMap<(filament_exact::NodeKey, filament_exact::Origin), fsl_foundation::Span>,
    /// ADR-012 §13.5, ADR-011 E7: this package's requirement records, one
    /// per claim site, keyed by the site's occurrence key. Read through
    /// [`Self::requirements`], the candidate step's own input
    /// (`fsl-route`), not dropped after `check`.
    requirements: claims::RequirementMap,
    /// FR-092/FR-093: every lowered, keyed node of this
    /// package's functions.
    semantic_graph: lowering::SemanticGraph,
    /// FR-952: the mode each function (by declaration index) was checked
    /// under (FR-495). A declared clause function (`invariant`,
    /// `precondition`) is always checked under `Linked`; a function body,
    /// an operation `body` clause function included, under the requested mode.
    function_check_modes: BTreeMap<usize, CheckMode>,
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
    clause_populations: BTreeMap<Location, ClausePopulationAuthority>,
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
    /// FR-081/FR-400: retain the effective views formed for the selected
    /// model aliases so package emission uses admitted facts directly.
    selected_views: BTreeMap<String, crate::model::normalize::EffectiveView>,
    /// Exact identity rows issued by model intake for the same selected
    /// documents, carried to the S4 link step.
    selected_rows: std::sync::Arc<crate::model::intake::SelectedExactRows>,
    /// FR-496: the complete operation frame lift for each selected model
    /// operation. `None` means there are no rows or the producer could not
    /// form a complete carrier; empty effects remain rows when an operation exists.
    operation_effects: Option<Vec<OperationFrameFact>>,
    /// FR-576: the body of each operation FR-496 keys, on the same key.
    /// `None` when there are no rows or a complete projection could not be
    /// formed.
    operation_bodies: Option<Vec<CheckedOperationBody>>,
    /// FSpec FR-322: the `model_root` key of each selection, in the same order.
    model_roots: Vec<filament_exact::NodeKey>,
    /// Correspondence keys assigned by checking, in model-root order.
    /// Formation refusals remain deferred until the writer reaches the node.
    model_correspondence_keys: Vec<Result<filament_exact::NodeKey, filament_exact::Stop>>,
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
    extension_definitions: crate::library::extension::SelectedDefinitions,
    /// FR-230: checked time sources, in source declaration order.
    time_sources: Vec<ModelTimeSource>,
    /// Final declared timed-root keys, in time-source order. A missing checked
    /// model owner leaves the key absent.
    time_source_root_keys: Vec<Option<Result<filament_exact::NodeKey, filament_exact::Stop>>>,
    /// FR-230/FR-251: exact checked time-unit scales used for timed clauses.
    time_units: time_units::TimeUnits,
    /// The FSL facts of each state clause, by its identity and claim.
    state_clause_facts:
        std::sync::Arc<BTreeMap<source_facts::StateClauseKey, source_facts::StateClauseFacts>>,
    /// The FSL facts of each kept operation clause.
    operation_clause_facts: std::sync::Arc<region::OperationClauseTable>,
    /// The FSL facts of each type invariant, by clause and owner.
    type_invariant_facts: std::sync::Arc<
        BTreeMap<type_invariant::TypeInvariantKey, type_invariant::TypeInvariantFacts>,
    >,
    /// What the checker keeps beside each timed model, by the model's position.
    timed_model_facts: std::sync::Arc<Vec<source_facts::TimedModelFacts>>,
    /// FR-367 "Member entries": the authored members of each source record,
    /// tuple and union that holds a clock directly.
    source_clock_members: BTreeMap<filament_exact::NodeKey, SourceClockMembers>,
    source_clock_results: BTreeMap<
        filament_checked::key::DeclarationKey,
        crate::model::spelling::SourceClockEntry,
    >,
    /// FR-569: each data parameter of each source object operation, by the
    /// object's node, the operation name and the parameter name: its
    /// type's node.
    source_parameter_nodes:
        BTreeMap<(filament_exact::NodeKey, String, String), filament_exact::NodeKey>,
    source_value_member_nodes: BTreeMap<(filament_exact::NodeKey, String), filament_exact::NodeKey>,
    source_result_nodes: BTreeMap<(filament_exact::NodeKey, String), filament_exact::NodeKey>,
    clock_declaration_table: crate::model::clock_reference::normalization::ClockDeclarationTable,
    /// The FSL-only facts of each checked refinement, index-aligned with
    /// `refinements`.
    refinement_facts: std::sync::Arc<Vec<source_facts::RefinementFacts>>,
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
    /// FR-1064: the unit's `induction` declarations, in declaration order,
    /// checked into [`Self::inductions`].
    induction_forms: Vec<fsl_forms::InductionDeclarationForm>,
    /// FR-1064: the checked `induction` declarations, in declaration order.
    inductions: Vec<induction::CheckedInduction>,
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
    /// The FSL-only facts of each checked protocol, index-aligned with
    /// `protocols`.
    protocol_facts: Vec<source_facts::ProtocolFacts>,
    /// FR-383: the unit's protocol names in authored declaration order,
    /// including declarations that have a scoped refusal.
    protocol_order: Vec<String>,
    /// FR-383: protocol declarations refused by their own checks while
    /// independent declarations continued through checking.
    protocol_refusals: std::sync::Arc<Vec<ProtocolCheckRefusal>>,
    /// Unit-level state-clause refusals retained by the protocol continuation
    /// path so independent protocols can still be emitted.
    unit_refusals: std::sync::Arc<Vec<SemanticCheckRefusal>>,
    /// The source region of the first of `unit_refusals`, once a caller has
    /// resolved it ([`SourceCheckedGraph::with_unit_refusals`]).
    unit_refusal_region: Option<SourceRegion>,
    /// Checked protocol classes retained for importing refinements (FR-147).
    protocol_classes: BTreeMap<String, refinement::ImportedProtocolClasses>,
    /// What the checker keeps beside each temporal clause, by its position.
    temporal_clause_facts: std::sync::Arc<Vec<source_facts::TemporalClauseFacts>>,
    /// What the checker keeps beside each hyper clause, by its position.
    hyper_clause_facts: std::sync::Arc<Vec<source_facts::HyperClauseFacts>>,
    /// FR-898: every emitted finite trace-set hyper clause, in declaration
    /// order, each carrying its `claim` occurrence.
    finite_hyper_nodes: Vec<hyper_clause::CheckedFiniteHyperClause>,
    /// What the checker keeps beside each step relation, by its position.
    step_relation_facts: std::sync::Arc<Vec<source_facts::RelationFacts>>,
    /// Each step relation's lowering before its implementation references
    /// are written, aligned with [`Self::step_relations`], so another
    /// abstraction relation can be bound.
    step_relation_lowerings: Vec<lowering::LoweredStepRelation>,
    /// What the checker keeps beside each state-graph claim, by its position.
    state_graph_claim_facts: std::sync::Arc<Vec<source_facts::StateGraphClaimFacts>>,
    /// FR-1036: source names and declaration spans for emitted synthesis claims.
    synthesis_claims: Vec<CheckedSynthesisClaim>,
    /// FR-754: checked synthesis expressions retained for the bounded runner.
    syntheses: filament_exact::StorageBox<Vec<CheckedSynthesis>>,
    /// FSpec FR-819: checked hybrid plan declarations, kept outside the
    /// finite-value synthesis request contract.
    hybrid_syntheses: filament_exact::StorageBox<Vec<CheckedHybridSynthesis>>,
    /// FR-447: every checked hybrid model, in declaration order.
    hybrid_models: Vec<CheckedHybridModel>,
    /// FR-447: every checked hybrid claim, in declaration order.
    hybrid_claims: Vec<CheckedHybridClaim>,
    /// FSpec FR-322-AC-344: the node, `claim` occurrence and declared name of
    /// each checked hybrid claim, in declaration order.
    hybrid_claim_sites: Vec<ClauseSite>,
    /// The FSL-only facts of the probabilistic claims, by claim index.
    probabilistic_facts: std::sync::Arc<source_facts::ProbabilisticModelFacts>,
    /// The declaration spans of the task-set records, by position.
    task_set_facts: source_facts::TaskSetFacts,
    /// FR-116, FR-121: each `model` alias's top-level declarations that are
    /// not operation owners, by artifact id: the nodes that cannot declare
    /// operations a frame names.
    model_non_owners: PackageTable<std::collections::BTreeSet<Identifier>>,
    /// FR-096: each protocol's own attempts' declared name spans,
    /// index-aligned with `protocols`, so an `Origin::ProtocolAttempt`
    /// resolves.
    attempt_spans: Vec<Vec<Option<fsl_foundation::Span>>>,
}

/// A checked clause's original model population and its optional finite bound.
#[derive(Clone, Debug)]
pub struct ClausePopulationDraft {
    /// The population identity in the original selected model.
    pub declaration: filament_checked::key::DeclarationKey,
    /// The authored label, inclusive maximum and canonical bound node.
    pub bound: Option<(String, u64, filament_exact::NodeKey)>,
}

#[derive(Clone)]
struct ClausePopulationAuthority {
    claim_record: usize,
    census: bool,
    /// Populations whose bounds the clause evaluator checks.
    domains: Vec<ClausePopulationDraft>,
    /// Complete census population set, when distinct from evaluator bounds.
    census_domains: Option<Vec<ClausePopulationDraft>>,
}

/// Debug writes every node key under one [`scoped`] table, so each node of
/// the package is written once however many collections hold it, and the
/// output is linear in the package. The fields are destructured by name, so a
/// field added to the struct without a line here does not compile.
impl DebugWith for SourceCheckedGraph {
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, table: &DebugTable) -> fmt::Result {
        let SourceCheckedGraph {
            use_captures: _,
            checked,
            source,
            profile_selections: _,
            sources,
            source_owners,
            function_sources,
            scope,
            evaluation_units,
            functions,
            occurrences,
            parameter_spans,
            requirements,
            function_check_modes,
            semantic_graph,
            dependency_references,
            equality_producer_data,
            equality_producer_identities,
            dispatch_producer_decisions,
            clause_populations: _,
            form_spans,
            type_spans,
            site_spans,
            synthesized_spans,
            clause_declaration_spans,
            embedding,
            selected_views,
            selected_rows,
            operation_effects,
            operation_bodies,
            model_roots,
            model_correspondence_keys: _,
            model_root_locations,
            header_layers,
            assurance_profile_selected,
            source_packages,
            source_object_identity_fields,
            extension_selections,
            extension_definitions,
            time_sources,
            time_source_root_keys: _,
            time_units,
            state_clause_facts: _,
            operation_clause_facts: _,
            type_invariant_facts: _,
            timed_model_facts: _,
            source_clock_members,
            source_clock_results,
            source_parameter_nodes,
            source_value_member_nodes,
            source_result_nodes,
            clock_declaration_table,
            refinement_facts: _,
            abstractions,
            model_names,
            abstraction,
            guarantee_forms,
            guarantees,
            induction_forms,
            inductions,
            composition_forms,
            compositions,
            verification_plans,
            verification_plan_domain_keys,
            temporal_subject_aliases,
            predicate_names,
            protocol_facts: _,
            protocol_order,
            protocol_refusals,
            unit_refusals,
            unit_refusal_region,
            protocol_classes,
            temporal_clause_facts: _,
            hyper_clause_facts: _,
            finite_hyper_nodes,
            step_relation_facts: _,
            step_relation_lowerings: _,
            state_graph_claim_facts: _,
            synthesis_claims,
            syntheses,
            hybrid_syntheses,
            hybrid_models,
            hybrid_claims,
            hybrid_claim_sites,
            probabilistic_facts: _,
            task_set_facts: _,
            model_non_owners,
            attempt_spans,
        } = self;
        f.debug_struct("SourceCheckedGraph")
            .field("checked", &With(&**checked, table))
            .field("source", &source)
            .field("sources", &sources)
            .field("source_owners", &source_owners)
            .field("function_sources", &function_sources)
            .field("scope", &With(scope, table))
            .field("evaluation_units", &evaluation_units)
            .field("functions", &With(functions, table))
            .field("occurrences", &With(occurrences, table))
            .field(
                "parameter_spans",
                &parameter_spans
                    .iter()
                    .map(|((node, origin), span)| ((NodeKeyDebug(node, table), origin), span))
                    .collect::<Vec<_>>(),
            )
            .field("requirements", &With(requirements, table))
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
            .field("form_spans", &form_spans)
            .field("type_spans", &type_spans)
            .field("site_spans", &site_spans)
            .field("synthesized_spans", &synthesized_spans)
            .field("clause_declaration_spans", &clause_declaration_spans)
            .field("embedding", &embedding)
            .field("selected_views", &selected_views)
            .field(
                "selected_exact_identity_rows",
                &(selected_rows.declarations(), selected_rows.fields()),
            )
            .field("selected_tuple_declaration_rows", &selected_rows.tuples())
            .field("operation_effects", &operation_effects)
            .field("operation_bodies", &operation_bodies)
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
            .field("extension_definitions", &extension_definitions.checked())
            .field("time_sources", &Seq(time_sources, table))
            .field("time_units", &With(time_units, table))
            .field("source_parameter_nodes", &source_parameter_nodes.len())
            .field(
                "source_value_member_nodes",
                &source_value_member_nodes.len(),
            )
            .field("source_result_nodes", &source_result_nodes.len())
            .field(
                "source_clock_members",
                &source_clock_members
                    .keys()
                    .map(|key| NodeKeyDebug(key, table))
                    .collect::<Vec<_>>(),
            )
            .field("source_clock_results", &source_clock_results)
            .field("clock_declaration_table", clock_declaration_table)
            .field("abstractions", &abstractions)
            .field("model_names", &model_names)
            .field("abstraction", &Maybe(abstraction, table))
            .field("guarantee_forms", &guarantee_forms)
            .field("guarantees", &guarantees)
            .field("induction_forms", &induction_forms)
            .field("inductions", &inductions)
            .field("composition_forms", &composition_forms)
            .field("compositions", &compositions)
            .field("verification_plans", &verification_plans)
            .field(
                "verification_plan_domain_keys",
                &verification_plan_domain_keys,
            )
            .field("temporal_subject_aliases", &temporal_subject_aliases)
            .field("predicate_names", &predicate_names)
            .field("protocol_order", protocol_order)
            .field("protocol_refusals", protocol_refusals)
            .field("unit_refusals", unit_refusals)
            .field("unit_refusal_region", unit_refusal_region)
            .field(
                "protocol_classes",
                &ValueMap(protocol_classes.iter(), table),
            )
            .field("finite_hyper_nodes", &finite_hyper_nodes)
            .field("synthesis_claims", &synthesis_claims)
            .field("syntheses", &syntheses)
            .field("hybrid_syntheses", &hybrid_syntheses)
            .field("hybrid_models", &hybrid_models)
            .field("hybrid_claims", &hybrid_claims)
            .field("hybrid_claim_sites", &hybrid_claim_sites)
            .field("model_non_owners", &model_non_owners)
            .field("attempt_spans", &attempt_spans)
            .finish()
    }
}

impl fmt::Debug for SourceCheckedGraph {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        scoped(f, self)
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
            import.graph.checked().state_clause(imported_name).is_some()
                || import
                    .graph
                    .checked()
                    .functions()
                    .callable(imported_name)
                    .is_some()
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

/// Where a refusal of the `verify` plan `name` is located: a spaced site key
/// that names no declared span, so the location itself resolves to no region,
/// but names the plan whose unit owns the spans its causes carry.
pub(crate) fn verification_plan_location(name: &str) -> Location {
    Location::root(Origin::TypeDeclaration {
        name: format!("verify {name}"),
    })
}

/// The plan name of a [`verification_plan_location`] site key; `None` for
/// any other origin name.
pub(crate) fn verification_plan_site_declaration(site: &str) -> Option<&str> {
    site.strip_prefix("verify ")
        .filter(|name| !name.is_empty() && !name.contains(' '))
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

/// The refinement name of a [`refinement_origin`] key; `None` for any other
/// origin name (a `refinement row` site key has spaces after the prefix).
#[ix_trace_rs::string_edge]
fn refinement_origin_declaration(site: &str) -> Option<&str> {
    site.strip_prefix("refinement ")
        .filter(|name| !name.is_empty() && !name.contains(' '))
}

/// Internal declared-span key for a timed source's qualified operation name.
fn time_operation_origin(index: usize) -> String {
    format!("time source {index} operation")
}

/// One [`CheckedOperationFrame`] per distinct (declaring type, operation
/// name) in `named`, in first-named order. Clauses, attempts, templates and
/// abstraction bindings naming one operation share its anchor and frame node
/// and the same frame occurrence (FR-105, FR-104-AC-5).
fn operation_frames<'a>(
    named: impl Iterator<Item = (&'a ClauseOperation, &'a lowering::OperationBinding)>,
    exact: exact_ops::Exact<'_>,
) -> Result<Vec<CheckedOperationFrame>, filament_exact::Stop> {
    let mut frames: Vec<CheckedOperationFrame> = Vec::new();
    for (operation, binding) in named {
        let seen = frames.iter().any(|known| {
            known.operation().declaring() == operation.declaring()
                && known.operation().declaration().name() == operation.declaration().name()
        });
        if !seen {
            frames.push(filament_checked::construct::checked_operation_frame(
                declaration_copy::clause_operation(operation, exact.bounds(), exact.storage())?,
                binding.anchor.clone(),
                binding.frame.clone(),
                binding.frame_origin.clone(),
            ));
        }
    }
    Ok(frames)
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
    exact: exact_ops::Exact<'_>,
) -> Result<check::ResolvedSignature, Vec<SemanticCheckRefusal>> {
    let mut refusals = Vec::new();
    let mut parameters = Vec::with_capacity(function.parameters.len());
    let types = scope.for_declaration(&function.name, exact);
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
fn type_admission(failure: filament_semantic_value::declaration::EnvironmentError) -> CheckCause {
    let cause = assemble::AssemblyCause::from_environment(failure);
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

/// [`type_admission`] located at the unit.
fn type_admission_refusal(
    failure: filament_semantic_value::declaration::EnvironmentError,
) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: root(Origin::Expression),
        cause: Box::new(type_admission(failure)),
    }
}

/// A refused staged-admission read as a refusal: a ceiling or storage failure
/// keeps its type-admission cause, anything else is a broken invariant.
fn pending_refusal(
    failure: filament_semantic_value::declaration::PendingFieldFailure,
) -> CheckCause {
    use filament_semantic_value::declaration::{EnvironmentError, PendingFieldFailure};
    match failure {
        PendingFieldFailure::Stopped(stop) => type_admission(EnvironmentError::Stopped(stop)),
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

/// The type a synthesis domain name denotes: a declared alias's type, or
/// the type an enum, composite or builtin name builds.
#[allow(clippy::large_enum_variant)] // a boxed ValueType would bypass the storage budget
enum DomainType<'a> {
    /// A declared alias's type.
    Alias(&'a ValueType),
    /// The type an enum, composite or builtin name builds.
    Named(ValueType),
}

impl DomainType<'_> {
    /// The denoted type.
    fn value_type(&self) -> &ValueType {
        match self {
            Self::Alias(value_type) => value_type,
            Self::Named(value_type) => value_type,
        }
    }
}

impl PackageDeclarations {
    #[ix_trace_rs::string_edge]
    fn synthesis_domain_type(&self, name: &str) -> Option<DomainType<'_>> {
        self.aliases
            .iter()
            .find_map(|(alias, value_type)| {
                (alias == name).then_some(DomainType::Alias(value_type))
            })
            .or_else(|| {
                self.enums
                    .iter()
                    .find(|enumeration| enumeration.name == name)
                    .map(|enumeration| DomainType::Named(ValueType::Enum(enumeration.shape())))
            })
            .or_else(|| {
                self.types
                    .composites()
                    .find(|composite| composite.name() == name)
                    .map(|composite| DomainType::Named(ValueType::Composite(composite.key())))
            })
            // The mathematical `Integer` is a builtin no declaration names;
            // it is the one builtin whose value set has no finite bound.
            .or_else(|| (name == "Integer").then_some(DomainType::Named(ValueType::Integer)))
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
    ) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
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
    ) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
        self.check_with_protocol_results_and_cancel(mode, limits, reward_evaluator, &Cancel::new())
    }

    /// [`Self::check`] under a caller-owned [`Cancel`] handle (FR-276): the
    /// contract meter, the measure pass and the typer's node charge poll it
    /// at every charge, so a cancelled handle stops the check at its next
    /// charge, inside a declaration as well as between them. The stop is a
    /// refusal list like a reached limit; a caller that holds the
    /// handle reads [`Cancel::tripped`] to tell the two apart.
    #[implements("FR-276-AC-2")]
    #[implements("FR-136-AC-8")]
    pub fn check_with_cancel(
        self,
        mode: CheckMode,
        limits: CheckingLimits,
        reward_evaluator: &dyn RewardEvaluator,
        cancel: &Cancel,
    ) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
        self.check_strict_with_execution(mode, limits, reward_evaluator, cancel, None)
    }

    /// The strict check under `execution`: a refused protocol refuses the
    /// unit, its refusals leading the returned list in the order found.
    #[implements("FR-147-AC-16")]
    fn check_strict_with_execution(
        self,
        mode: CheckMode,
        limits: CheckingLimits,
        reward_evaluator: &dyn RewardEvaluator,
        cancel: &Cancel,
        execution: Option<(&filament_exact::Bounds, &filament_exact::StorageBudget)>,
    ) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
        let mut protocol_refusals = Vec::new();
        let outcome = self.check_retaining_protocols_with_execution(
            mode,
            limits,
            cancel,
            reward_evaluator,
            ProtocolRefusals::StopAfterRefinements,
            &mut protocol_refusals,
            execution,
        );
        let flatten = |results: Vec<ProtocolCheckRefusal>| -> Vec<SemanticCheckRefusal> {
            results
                .into_iter()
                .flat_map(|result| result.refusals)
                .collect()
        };
        match outcome {
            Ok(graph) if graph.protocol_refusals.is_empty() => Ok(graph),
            Ok(graph) => {
                let protocol_refusals = std::sync::Arc::try_unwrap(graph.protocol_refusals)
                    .unwrap_or_else(|_| unreachable!("fresh checked graph has one owner"));
                Err(flatten(protocol_refusals))
            }
            // The check stopped after the refinements, so the protocol
            // refusals lead the list, in the order they were found. A
            // cancelled check already carries them in its list.
            Err(refusals) if cancel.tripped().is_some() => Err(refusals),
            Err(refusals) => {
                let mut all = flatten(std::mem::take(&mut protocol_refusals));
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
    ) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
        self.check_retaining_protocols(
            mode,
            limits,
            cancel,
            reward_evaluator,
            ProtocolRefusals::KeepIndependent(StateClauseRefusals::Refuse),
            &mut Vec::new(),
        )
    }

    /// Continue through a unit-level state-clause refusal so independent
    /// protocol declarations can still be checked and reported by the
    /// compiler. Public strict and protocol-results entry points keep their
    /// established stop behavior.
    #[implements("FR-503-AC-6")]
    pub fn check_with_protocol_continuation_and_cancel(
        self,
        mode: CheckMode,
        limits: CheckingLimits,
        reward_evaluator: &dyn RewardEvaluator,
        cancel: &Cancel,
    ) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
        self.check_retaining_protocols(
            mode,
            limits,
            cancel,
            reward_evaluator,
            ProtocolRefusals::KeepIndependent(StateClauseRefusals::KeepOnUnit),
            &mut Vec::new(),
        )
    }

    /// The check proper. `protocol_check_refusals` receives every refusal a
    /// protocol declaration's own checks produced, including when a later
    /// unit-level refusal prevents a graph from being returned.
    /// `policy` says where the check ends once a protocol or a state clause
    /// refuses.
    #[implements(
        "FR-503-AC-5",
        "FR-503-AC-6",
        "FR-503-AC-8",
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
        self,
        mode: CheckMode,
        limits: CheckingLimits,
        cancel: &Cancel,
        reward_evaluator: &dyn RewardEvaluator,
        policy: ProtocolRefusals,
        protocol_check_refusals: &mut Vec<ProtocolCheckRefusal>,
    ) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
        self.check_retaining_protocols_with_execution(
            mode,
            limits,
            cancel,
            reward_evaluator,
            policy,
            protocol_check_refusals,
            None,
        )
    }

    fn check_retaining_protocols_with_execution(
        self,
        mode: CheckMode,
        limits: CheckingLimits,
        cancel: &Cancel,
        reward_evaluator: &dyn RewardEvaluator,
        policy: ProtocolRefusals,
        protocol_check_refusals: &mut Vec<ProtocolCheckRefusal>,
        execution: Option<(&filament_exact::Bounds, &filament_exact::StorageBudget)>,
    ) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
        let run = CheckRun {
            mode,
            limits,
            cancel: cancel.clone(),
            reward_evaluator,
            policy,
            execution,
        };
        let admitted = retaining::admission::admit(self, &run)?;
        let (mut environment, mut spans, function_inputs, clause_inputs, task_sets, remaining) =
            retaining::environment::build(admitted, &run)?;
        let (mut functions, mut budget) =
            retaining::functions::check(function_inputs, &remaining, &mut environment, &run)?;
        // The model admission stays pending, under its own bounds and
        // storage, until the conformance stage has judged every redefinition.
        let staging = run.stage_exec();
        let pending = environment
            .staged_types
            .take()
            .map(|staged| staged.stage(staging.bounds(), staging.storage()))
            .transpose()
            .map_err(|failure| vec![type_admission_refusal(failure)])?
            .map(std::cell::RefCell::new);
        let clauses = retaining::clauses::check(
            clause_inputs,
            &remaining,
            &environment,
            pending
                .as_ref()
                .map(|pending| pending as &dyn check::StagedReads),
            &functions,
            &mut spans,
            &mut budget,
            &run,
        )?;
        let checked = retaining::protocols::check(
            clauses,
            &remaining,
            &mut environment,
            pending,
            &functions,
            &mut budget,
            &run,
            protocol_check_refusals,
        )?;
        let mut unit_refusals = checked.unit_refusals;
        let later_stages = || {
            let claimed = retaining::claim_drafts::check(
                &remaining.declarations,
                environment,
                task_sets,
                retaining::claim_drafts::Earlier {
                    functions: &functions,
                    clauses: &checked.clauses,
                    protocols: &checked.protocols,
                },
                &mut budget,
                &run,
                checked.refusals,
            )?;
            let (remaining, time_sources) = remaining.hand_over_time_sources();
            let lowered = retaining::lowering::check(
                retaining::lowering::Earlier {
                    unit: &remaining.declarations,
                    regions: &remaining.regions,
                    environment: &claimed.environment,
                    functions: &mut functions,
                    spans: &mut spans,
                },
                retaining::lowering::Rewritten {
                    clauses: checked.clauses,
                    protocols: checked.protocols,
                    claims: claimed.claims,
                    time_sources,
                },
                &mut budget,
                &run,
                protocol_check_refusals,
            )?;
            let (value_claims, functions) = functions.split_claims();
            let recorded = retaining::records::check(
                retaining::records::Earlier {
                    unit: &remaining.declarations,
                    time_sources: &lowered.time_sources,
                    environment: &claimed.environment,
                    lowered: &lowered.lowered,
                    spans: &mut spans,
                },
                retaining::records::Rewritten {
                    value_claims,
                    inputs: lowered.record_inputs,
                    clauses: lowered.clauses,
                    protocols: lowered.protocols,
                    claims: lowered.claims,
                },
                &run,
            )?;
            retaining::assembly::assemble(
                retaining::assembly::Input {
                    remaining,
                    environment: claimed.environment,
                    spans,
                    functions,
                    budget,
                    task_sets: claimed.task_sets,
                    lowered: lowered.lowered,
                    time_sources: lowered.time_sources,
                    recorded,
                    unit_refusals: &unit_refusals,
                },
                &run,
                protocol_check_refusals,
            )
        };
        match later_stages() {
            Ok(graph) => Ok(graph.with_unit_refusals(unit_refusals, None)),
            Err(found) => {
                unit_refusals.extend(found);
                Err(unit_refusals)
            }
        }
    }
}

impl SourceCheckedGraph {
    /// A copy of this graph under `bounds` and `storage`: retained shared
    /// records are shared, everything else is copied.
    ///
    /// # Errors
    ///
    /// The [`filament_exact::Stop`] of a copy.
    pub fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(Self {
            use_captures: self.use_captures.clone(),
            checked: self.checked.clone(),
            source: self.source.clone(),
            profile_selections: self.profile_selections.clone(),
            sources: self.sources.clone(),
            source_owners: self.source_owners.clone(),
            function_sources: self.function_sources.clone(),
            scope: self.scope.checked_copy(bounds, storage)?,
            evaluation_units: self.evaluation_units.clone(),
            functions: self.functions.clone(),
            occurrences: self.occurrences.clone(),
            parameter_spans: self.parameter_spans.clone(),
            requirements: self.requirements.clone(),
            semantic_graph: self.semantic_graph.checked_copy(bounds, storage)?,
            function_check_modes: self.function_check_modes.clone(),
            dependency_references: self.dependency_references.clone(),
            equality_producer_data: self
                .equality_producer_data
                .iter()
                .map(|(key, data)| Ok((key.clone(), data.checked_copy(bounds, storage)?)))
                .collect::<Result<_, filament_exact::Stop>>()?,
            equality_producer_identities: self
                .equality_producer_identities
                .iter()
                .map(|(key, identity)| Ok((key.clone(), identity.checked_copy(bounds, storage)?)))
                .collect::<Result<_, filament_exact::Stop>>()?,
            dispatch_producer_decisions: self
                .dispatch_producer_decisions
                .iter()
                .map(|(key, decision)| Ok((key.clone(), decision.checked_copy(bounds, storage)?)))
                .collect::<Result<_, filament_exact::Stop>>()?,
            clause_populations: self.clause_populations.clone(),
            form_spans: self.form_spans.clone(),
            type_spans: self.type_spans.clone(),
            site_spans: self.site_spans.clone(),
            synthesized_spans: self.synthesized_spans.clone(),
            clause_declaration_spans: self.clause_declaration_spans.clone(),
            embedding: self.embedding.clone(),
            selected_views: self.selected_views.clone(),
            selected_rows: self.selected_rows.clone(),
            operation_effects: self.operation_effects.clone(),
            operation_bodies: self.operation_bodies.clone(),
            model_roots: self.model_roots.clone(),
            model_correspondence_keys: self.model_correspondence_keys.clone(),
            model_root_locations: self.model_root_locations.clone(),
            header_layers: self.header_layers.clone(),
            assurance_profile_selected: self.assurance_profile_selected,
            source_packages: self.source_packages.clone(),
            source_object_identity_fields: self.source_object_identity_fields.clone(),
            extension_selections: self.extension_selections.clone(),
            extension_definitions: self.extension_definitions.clone(),
            time_sources: self
                .time_sources
                .iter()
                .map(|source| source.checked_copy(bounds, storage))
                .collect::<Result<_, _>>()?,
            time_source_root_keys: self.time_source_root_keys.clone(),
            time_units: self.time_units.clone(),
            state_clause_facts: self.state_clause_facts.clone(),
            operation_clause_facts: self.operation_clause_facts.clone(),
            type_invariant_facts: self.type_invariant_facts.clone(),
            timed_model_facts: self.timed_model_facts.clone(),
            source_clock_members: self.source_clock_members.clone(),
            source_clock_results: self.source_clock_results.clone(),
            source_parameter_nodes: self.source_parameter_nodes.clone(),
            source_value_member_nodes: self.source_value_member_nodes.clone(),
            source_result_nodes: self.source_result_nodes.clone(),
            clock_declaration_table: self.clock_declaration_table.clone(),
            refinement_facts: self.refinement_facts.clone(),
            abstractions: self.abstractions.clone(),
            model_names: self.model_names.clone(),
            abstraction: self.abstraction.clone(),
            guarantee_forms: self.guarantee_forms.clone(),
            guarantees: self.guarantees.clone(),
            induction_forms: self.induction_forms.clone(),
            inductions: self.inductions.clone(),
            composition_forms: self.composition_forms.clone(),
            compositions: self.compositions.clone(),
            verification_plans: self.verification_plans.clone(),
            verification_plan_domain_keys: self.verification_plan_domain_keys.clone(),
            temporal_subject_aliases: self.temporal_subject_aliases.clone(),
            predicate_names: self.predicate_names.clone(),
            protocol_facts: self.protocol_facts.clone(),
            protocol_order: self.protocol_order.clone(),
            protocol_refusals: self.protocol_refusals.clone(),
            unit_refusals: self.unit_refusals.clone(),
            unit_refusal_region: self.unit_refusal_region.clone(),
            protocol_classes: self.protocol_classes.clone(),
            temporal_clause_facts: self.temporal_clause_facts.clone(),
            hyper_clause_facts: self.hyper_clause_facts.clone(),
            finite_hyper_nodes: self
                .finite_hyper_nodes
                .iter()
                .map(|clause| clause.checked_copy(bounds, storage))
                .collect::<Result<_, _>>()?,
            step_relation_facts: self.step_relation_facts.clone(),
            step_relation_lowerings: self.step_relation_lowerings.clone(),
            state_graph_claim_facts: self.state_graph_claim_facts.clone(),
            synthesis_claims: self.synthesis_claims.clone(),
            syntheses: self.syntheses.clone(),
            hybrid_syntheses: self.hybrid_syntheses.clone(),
            hybrid_models: self
                .hybrid_models
                .iter()
                .map(|model| model.checked_copy(bounds, storage))
                .collect::<Result<_, _>>()?,
            hybrid_claims: self
                .hybrid_claims
                .iter()
                .map(|claim| claim.checked_copy(bounds, storage))
                .collect::<Result<_, _>>()?,
            hybrid_claim_sites: self.hybrid_claim_sites.clone(),
            probabilistic_facts: self.probabilistic_facts.clone(),
            task_set_facts: self.task_set_facts.clone(),
            model_non_owners: self.model_non_owners.clone(),
            attempt_spans: self.attempt_spans.clone(),
        })
    }

    /// Populations checked for the exact claim of a source temporal clause.
    pub fn temporal_clause_populations(
        &self,
        clause: &filament_exact::NodeKey,
        claim: &filament_exact::Origin,
    ) -> Option<&[ClausePopulationDraft]> {
        let site = self.occurrences.resolve(clause.clone(), claim)?;
        let authority = self.clause_populations.get(site)?;
        authority.census.then_some(authority.domains.as_slice())
    }

    /// The population authority of each executable clause, with the exact
    /// checker-selected claim. A missing claim indicates an inconsistent product.
    /// The flag marks a clause whose authority is the standalone census.
    #[allow(clippy::type_complexity)]
    pub fn clause_populations(
        &self,
    ) -> impl Iterator<
        Item = (
            Option<(&filament_exact::NodeKey, &filament_exact::Origin)>,
            bool,
            &[ClausePopulationDraft],
            &[ClausePopulationDraft],
        ),
    > {
        self.clause_populations.values().map(|authority| {
            let occurrence = self.use_captures.record::<()>(authority.claim_record).ok();
            (
                occurrence,
                authority.census,
                authority.domains.as_slice(),
                authority
                    .census_domains
                    .as_deref()
                    .unwrap_or(authority.domains.as_slice()),
            )
        })
    }
    /// Derive each `guarantee` declaration's facts against the relation the
    /// graph holds, under `exact`. The outer error is the kernel stop that
    /// ended the derivation, with the index of the declaration it stopped.
    #[allow(clippy::type_complexity)]
    fn derive_guarantees(
        &mut self,
        exact: exact_ops::Exact<'_>,
    ) -> Result<Result<(), Vec<(usize, guarantee::GuaranteeRefusal)>>, (usize, filament_exact::Stop)>
    {
        match self.check_declared_guarantees(exact)? {
            Ok(guarantees) => {
                self.guarantees = guarantees;
                Ok(Ok(()))
            }
            Err(refusals) => Ok(Err(refusals)),
        }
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
    /// The derivation copies and records under `bounds` and `storage`; their
    /// stop is a refusal too.
    #[implements("FR-306-AC-5")]
    pub fn bind_abstraction(
        shared: &mut std::sync::Arc<Self>,
        bindings: &[AuthoredBinding],
        sites: Vec<Location>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(), Vec<AbstractionRefusal>> {
        let relation = shared
            .check_abstraction(bindings, bounds, storage)?
            .with_sites(sites);
        let mut graph = shared
            .checked_copy(bounds, storage)
            .map_err(|stop| vec![AbstractionRefusal::Stopped(stop)])?;
        graph.abstraction = Some(relation);
        let exact = exact_ops::Exact::new(bounds, storage);
        graph
            .derive_guarantees(exact)
            .map_err(|(_, stop)| vec![AbstractionRefusal::Stopped(stop)])?
            .map_err(|found| {
                found
                    .into_iter()
                    .map(|(_, refusal)| AbstractionRefusal::Guarantee(Box::new(refusal)))
                    .collect::<Vec<_>>()
            })?;
        let relations = graph
            .retract_step_relations(exact)
            .map_err(|stop| vec![AbstractionRefusal::Stopped(stop)])?;
        let lowered_relations = graph.step_relation_lowerings.clone();
        finish_step_relations(&mut graph, relations, lowered_relations, None, exact).map_err(
            |found| {
                found
                    .into_iter()
                    .map(|refusal| match *refusal.cause {
                        CheckCause::Abstraction(cause) => *cause,
                        // A stop is the observed cause, never a finding.
                        CheckCause::Stopped(stop) => AbstractionRefusal::Stopped(stop),
                        // Every other refusal of the derivation is an invariant.
                        _ => AbstractionRefusal::Internal(
                            filament_semantic_value::catalog::InternalFault::new(
                                "check.abstraction",
                                "step-relations-derive-for-a-bound-relation",
                            ),
                        ),
                    })
                    .collect::<Vec<_>>()
            },
        )?;
        *shared = std::sync::Arc::new(graph);
        Ok(())
    }

    /// Take out what [`finish_step_relations`] added for each step relation,
    /// and give the relations back to be finished again.
    fn retract_step_relations(
        &mut self,
        exact: exact_ops::Exact<'_>,
    ) -> Result<Vec<hyper_clause::RelationDraft>, filament_exact::Stop> {
        let checked = std::sync::Arc::clone(&self.checked);
        let relations = checked.step_relations();
        let facts = std::mem::take(&mut self.step_relation_facts);
        let mut claims = std::collections::HashSet::new();
        for relation in relations.iter() {
            if let Some(key) = relation.identity() {
                self.semantic_graph.remove_finalized(key);
                self.occurrences
                    .retract_last(key, family::OccurrenceRole::Declaration);
                self.occurrences
                    .retract_last(key, family::OccurrenceRole::Claim);
            }
            claims.extend(relation.occurrence().cloned());
        }
        self.requirements = std::mem::take(&mut self.requirements).without(&claims, exact)?;
        relations
            .iter()
            .zip(facts.iter())
            .map(|(relation, facts)| {
                hyper_clause::RelationDraft::of_published(relation, facts, exact)
            })
            .collect()
    }
}

/// QSL-552: finalize FR-180 claims after the checked abstraction relation is
/// known, because the implementation reference participates in claim
/// identity and the abstraction node is keyed from the assembled graph.
#[implements("FR-306-AC-6")]
fn finish_step_relations(
    graph: &mut SourceCheckedGraph,
    checked: Vec<hyper_clause::RelationDraft>,
    lowered: Vec<lowering::LoweredStepRelation>,
    authoring: Option<&AuthoringObservation>,
    exact: exact_ops::Exact<'_>,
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
        let has_bound_frame = relation.executions.iter().any(|execution| {
            abstraction.is_some_and(|relation| {
                relation
                    .get(&AbstractionKey::Frame(execution.operation().clone()))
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
                    .abstraction_nodes(relation, exact.bounds(), exact.storage())
                    .map_err(|stop| vec![self::stage_exec::stop_refusal(&location, &stop)])?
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
            graph.checked().package_name(),
            exact,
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
        let stopped = |stop: filament_exact::Stop| vec![stage_exec::stop_refusal(&location, &stop)];
        graph
            .occurrences
            .record(
                key.clone(),
                family::OccurrenceRole::Declaration,
                location.clone(),
                exact,
            )
            .map_err(stopped)?;
        let claim_origin = graph
            .occurrences
            .record(
                key.clone(),
                family::OccurrenceRole::Claim,
                location.clone(),
                exact,
            )
            .map_err(stopped)?;
        let occurrence = OccurrenceKey::new(claims::wire(key.clone()), claim_origin);
        if let Some(query) = authoring {
            query.with_state(|state| {
                if state.charge(1, core::mem::size_of::<(Origin, OccurrenceKey)>()) {
                    state.owners.insert(
                        relation.typed_body.root().location().origin.clone(),
                        occurrence.clone(),
                    );
                }
            });
        }
        let requirements = temporal_clause::claim_requirements(
            &relation.claim,
            None,
            claims::wire(key.clone()),
            &[],
            &[],
            &[],
        )
        .map_err(|_| {
            vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]
        })?;
        let record = claims::RequirementRecord::model_claim(
            requirements,
            claims::wire(boolean.clone()),
            exact.bounds(),
            exact.storage(),
        )
        .map_err(stopped)?;
        added.push((occurrence.clone(), record));
        if let Some(code_claim) = abstraction.and_then(|abstraction| {
            hyper_clause::relation_code_claim(&relation.executions, &relation.facts, abstraction)
        }) {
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
                exact,
            )
            .map_err(stopped)?;
            added.push((occurrence.clone(), code_record));
        }
        relations.push(relation.publish(Some(key), Some(occurrence)));
    }
    let (relations, relation_facts): (Vec<_>, Vec<_>) = relations.into_iter().unzip();
    graph.step_relation_facts = std::sync::Arc::new(relation_facts);
    graph.requirements = std::mem::take(&mut graph.requirements)
        .extended(added, exact)
        .map_err(|stop| vec![stage_exec::stop_refusal(&root(Origin::Expression), &stop)])?
        .map_err(|_| {
            vec![SemanticCheckRefusal {
                location: root(Origin::Expression),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnkeyableRequirements,
                ))),
            }]
        })?;
    graph
        .bind_step_relations(relations, exact)
        .map_err(|stop| vec![stage_exec::stop_refusal(&root(Origin::Expression), &stop)])?;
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
    deferred: Vec<SemanticCheckRefusal>,
) -> Vec<SemanticCheckRefusal> {
    found.extend(deferred);
    found
}

/// Each `model` alias's object types by artifact id (the `T` of
/// `ix://<package>/T`), and every object type's effective identity by
/// declaration key: the tables field selection and population keys read.
fn model_object_tables(
    models: &[AdmittedModel],
    exact: exact_ops::Exact<'_>,
) -> Result<(ModelTypeTable, TypeIdentities), filament_exact::Stop> {
    type_tables(models, |model| Box::new(model.object_types()), exact)
}

/// FR-115, FR-121: the same tables over every operation owner (an object
/// type, a process or a state machine): the tables
/// [`SourceCheckedGraph::resolve_operation`] and [`SourceCheckedGraph::operation_frame`]
/// read. The artifact id is derived once here, so a selection resolves by
/// map lookup.
fn model_owner_tables(
    models: &[AdmittedModel],
    exact: exact_ops::Exact<'_>,
) -> Result<(ModelTypeTable, TypeIdentities), filament_exact::Stop> {
    type_tables(models, |model| Box::new(model.operation_owners()), exact)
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
    exact: exact_ops::Exact<'_>,
) -> Result<(ModelTypeTable, TypeIdentities), filament_exact::Stop> {
    let mut by_alias = ModelTypeTable::default();
    let mut identities = BTreeMap::new();
    for model in models {
        let mut objects = BTreeMap::new();
        for (key, id) in select(model) {
            identities.insert(key.clone(), id);
            if let Some(artifact) = artifact_identifier(key, exact)? {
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
    Ok((by_alias, identities))
}

/// The artifact id (the `T` of `ix://<package>/T`) of the declaration `key`
/// names, retained under `exact`; `None` when its segment is no identifier.
fn artifact_identifier(
    key: &filament_checked::key::DeclarationKey,
    exact: exact_ops::Exact<'_>,
) -> Result<Option<Identifier>, filament_exact::Stop> {
    let Some(artifact) = crate::model::intake::type_identity_segment(&key.package, &key.node)
    else {
        return Ok(None);
    };
    match Identifier::construct(artifact.into(), exact.bounds(), exact.storage()) {
        Ok(identifier) => Ok(Some(identifier)),
        Err(filament_exact::Stop::Semantic(filament_exact::SemanticStop::InvalidIdentifier)) => {
            Ok(None)
        }
        Err(stop) => Err(stop),
    }
}

/// FR-116, FR-121: each `model` alias's top-level declarations that are not
/// operation owners, by artifact id.
fn model_non_owner_tables(
    models: &[AdmittedModel],
    exact: exact_ops::Exact<'_>,
) -> Result<PackageTable<std::collections::BTreeSet<Identifier>>, filament_exact::Stop> {
    let mut table: PackageTable<std::collections::BTreeSet<Identifier>> = PackageTable::default();
    for model in models {
        let Some(alias) = model.alias() else {
            continue;
        };
        let mut names = Vec::new();
        for key in model.non_owner_declarations() {
            if let Some(name) = artifact_identifier(key, exact)? {
                names.push(name);
            }
        }
        table
            .entry(alias, &model.selection().identity)
            .extend(names);
    }
    Ok(table)
}

/// ADR-012 §15.7: each `model` alias's population declarations by artifact
/// id (the `P` of `ix://<package>/P`), each with the canonical member type
/// and ordinal [`AdmittedModel::population_domains`] gives it -- the same
/// iterator a requirement record's population domain comes from.
fn model_population_tables(
    models: &[AdmittedModel],
    exact: exact_ops::Exact<'_>,
) -> Result<PackageTable<BTreeMap<Identifier, PopulationDomain>>, filament_exact::Stop> {
    let mut table: PackageTable<BTreeMap<Identifier, PopulationDomain>> = PackageTable::default();
    for model in models {
        let Some(alias) = model.alias() else {
            continue;
        };
        let mut populations = Vec::new();
        for (ordinal, population, object) in model.population_domains() {
            let Some(artifact) = artifact_identifier(&population.key, exact)? else {
                continue;
            };
            let maximum = model
                .population_bound(&population.key)
                .map(|bound| bound.maximum);
            populations.push((
                artifact,
                filament_checked::construct::population_domain(object, ordinal, maximum),
            ));
        }
        table
            .entry(alias, &model.selection().identity)
            .extend(populations);
    }
    Ok(table)
}

/// FR-380: each `bound` declaration the admitted models hold, ascending by
/// label (a label names one bound, so the order depends on no declaration
/// order).
fn checked_population_bounds(
    models: &[AdmittedModel],
    exact: exact_ops::Exact<'_>,
) -> Result<Vec<CheckedPopulationBound>, filament_exact::Stop> {
    let mut bounds: Vec<CheckedPopulationBound> = Vec::new();
    for model in models {
        let Some(alias) = model.alias() else {
            continue;
        };
        for bound in model.population_bounds() {
            let Some(population) = artifact_identifier(&bound.population, exact)? else {
                continue;
            };
            bounds.push(filament_checked::construct::checked_population_bound(
                bound.label.clone(),
                alias.to_owned(),
                population,
                bound.maximum,
            ));
        }
    }
    bounds.sort_by(|left, right| left.label().cmp(right.label()));
    Ok(bounds)
}

/// FR-304: each admitted population's declaration key, with the population
/// domain [`AdmittedModel::population_domains`] gives it.
fn population_key_table(
    models: &[AdmittedModel],
) -> BTreeMap<filament_checked::key::DeclarationKey, PopulationDomain> {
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
                        filament_checked::construct::population_domain(object, ordinal, maximum),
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
    domain: PopulationDomain,
) -> Result<
    filament_semantic_value::bound::DomainKey,
    filament_semantic_value::catalog::InternalFault,
> {
    let node =
        object_node_of(object_types, object_nodes, domain.object().clone()).ok_or_else(|| {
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

impl SourceCheckedGraph {
    /// FR-400: the evaluation-visible content of this check.
    #[implements("FR-400-AC-68")]
    pub fn checked(&self) -> &std::sync::Arc<filament_checked::CheckedGraph> {
        &self.checked
    }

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
        self.checked
            .protocol_node_keys(name)
            .and_then(|keys| keys.clause())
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

    /// The declared root key assigned to the indexed checked time source.
    /// A retained formation refusal is reported when emission reaches that root.
    #[implements("FR-093-CON-2")]
    pub fn time_source_root_key(
        &self,
        index: usize,
    ) -> Option<Result<&filament_exact::NodeKey, &filament_exact::Stop>> {
        self.time_source_root_keys
            .get(index)?
            .as_ref()
            .map(Result::as_ref)
    }

    /// FR-251: the exact scale of a checked time unit to seconds, or the
    /// checked reason the name is not a linear time unit. The lookup runs
    /// under `bounds` and `storage`; their stop is
    /// [`TimeUnitCause::Stopped`].
    pub fn time_unit_scale(
        &self,
        unit: &str,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<&filament_exact::Rational, TimeUnitCause> {
        self.time_units
            .scale(unit, exact_ops::Exact::new(bounds, storage))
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
            self.checked.model_selections(),
            &self.source_packages,
        )
        .with_clock_declaration_table(&self.clock_declaration_table)
    }

    /// The complete clock declaration table validated before S3 publication.
    pub fn clock_declaration_table(
        &self,
    ) -> &crate::model::clock_reference::normalization::ClockDeclarationTable {
        &self.clock_declaration_table
    }

    fn check_clock_declaration_table(
        &mut self,
        exact: exact_ops::Exact<'_>,
    ) -> Result<(), Vec<SemanticCheckRefusal>> {
        use crate::model::clock_reference::normalization::{
            ClockDeclarationResolutionError, ClockDeclarationTable,
        };

        if self.checked.timed_models().is_empty() {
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
        let declarations = source_declarations_from_graph(self, exact.bounds(), exact.storage())
            .map_err(|stop| vec![stage_exec::stop_refusal(&root(Origin::Expression), &stop)])?
            .map_err(internal)?;
        let mut entries = Vec::new();
        let mut run_places = Vec::new();
        let mut locations = BTreeMap::new();
        for (model, model_facts) in self
            .checked
            .timed_models()
            .iter()
            .zip(self.timed_model_facts.iter())
        {
            let Some(index) = self
                .time_sources
                .iter()
                .position(|source| timed_model::timed_by(model, source))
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
                        ClockDeclarationResolutionError::Stopped(stop) => {
                            return vec![stage_exec::stop_refusal(&location, &stop)];
                        }
                    }),
                }]
            };
            for ((clock, clock_facts), node) in model
                .clocks()
                .iter()
                .zip(model_facts.clocks())
                .zip(model.place_nodes())
            {
                if clock.slots().any(|shape| shape.is_map()) {
                    continue;
                }
                let template = declarations
                    .clock_template_rows(
                        clock.path(),
                        clock_facts.resolved_path(),
                        exact.bounds(),
                        exact.storage(),
                    )
                    .map_err(resolution)?;
                let origin = declarations
                    .clock_origin_rows(
                        clock.path(),
                        clock_facts.resolved_path(),
                        exact.bounds(),
                        exact.storage(),
                    )
                    .map_err(resolution)?;
                locations.insert(origin.clone(), location.clone());
                run_places.push((node.clone(), clock.owner().clone(), template.clone()));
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

    /// The identity of the domain package that owns the obligation `claim`
    /// names, FR-621's certificate `model` (FSpec FR-201, FR-412): the package
    /// of a temporal clause's `over` object type, else the package's one model
    /// selection. `None` when the claim names no single owning package: a
    /// package with no model selection, or several and a claim with no `over`
    /// object type.
    pub fn owning_model(&self, claim: &filament_exact::NodeKey) -> Option<&str> {
        let over = self
            .checked()
            .temporal_clauses()
            .iter()
            .find(|clause| clause.identity() == claim)
            .and_then(|clause| match &clause.clause().over().1 {
                ValueType::Reference(object_type) => Some(object_type.original().package()),
                _ => None,
            });
        let hybrid = self
            .hybrid_claim_sites()
            .iter()
            .find(|site| &site.identity == claim)
            .map(|site| site.identity.package());
        over.or(hybrid)
            .or_else(|| match self.checked().model_selections() {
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

    /// The S4 link handoff of the exact identity rows model intake issued.
    /// The checked package holds them from the link on, at its Contract IR
    /// projection boundary (FR-400); nothing reads them from this record.
    #[must_use]
    pub fn selected_rows_handoff(&self) -> std::sync::Arc<crate::model::intake::SelectedExactRows> {
        std::sync::Arc::clone(&self.selected_rows)
    }

    /// FR-496: the complete selected-document operation effect carrier,
    /// absent when no rows exist or a complete projection could not be formed.
    pub fn operation_effects(&self) -> Option<&[OperationFrameFact]> {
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

    /// FSpec FR-322: each selection with its `model_root` node key, in
    /// `model_selections` order.
    pub fn model_roots(
        &self,
    ) -> impl Iterator<Item = (&DomainPackageRef, filament_exact::NodeKey)> {
        self.checked
            .model_selections()
            .iter()
            .zip(self.model_roots.iter().cloned())
    }

    /// The source selection location that owns each `model_root`, in the
    /// same order as [`Self::model_roots`].
    pub fn model_root_locations(&self) -> &[filament_semantic_value::location::ExpressionLocation] {
        &self.model_root_locations
    }

    /// The authored aliases and exact model identities of this graph's root unit.
    ///
    /// # Errors
    /// The original producer's refusal, before the next inspection or copy.
    #[implements("FR-531-AC-84")]
    pub fn visit_root_model_aliases<'a, B: SourceUseBudget>(
        &'a self,
        budget: &mut B,
        visit: impl FnMut(&'a str, &'a str, SourceUseLocus, &mut B) -> Result<(), B::Error>,
    ) -> Result<(), B::Error> {
        self.scope
            .model_spellings()
            .visit_authored_models(self.source(), budget, visit)
    }

    /// The correspondence key assigned to the indexed selected model root.
    /// A retained formation refusal is reported when emission reaches that node.
    #[implements("FR-093-CON-2")]
    pub fn model_correspondence_key(
        &self,
        index: usize,
    ) -> Option<Result<&filament_exact::NodeKey, &filament_exact::Stop>> {
        self.model_correspondence_keys
            .get(index)
            .map(Result::as_ref)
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
    pub fn extension_definitions(&self) -> &crate::library::extension::SelectedDefinitions {
        &self.extension_definitions
    }

    /// FR-001: the checked package's primary native source unit. Consumers
    /// of every contributing source should use [`Self::sources`] and
    /// owner-aware regions.
    pub fn source(&self) -> &fsl_foundation::source::provenance::RawSourceRef {
        &self.source
    }

    /// Every source reference contributing a declaration or imported clause body, in canonical
    /// `(authority, identity)` order.
    #[implements("FR-105-AC-21")]
    pub fn sources(&self) -> Vec<&fsl_foundation::source::provenance::RawSourceRef> {
        self.sources
            .iter()
            .chain(
                self.operation_clause_facts
                    .values()
                    .filter_map(|facts| facts.source.as_ref()),
            )
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .collect()
    }

    /// The retained decoded text of this checked operation, kind and authored position.
    #[implements("FR-105-AC-21")]
    pub fn operation_clause_source(
        &self,
        clause: &CheckedOperationClause,
    ) -> Option<(&fsl_foundation::source::provenance::RawSourceRef, &str)> {
        let facts = self
            .operation_clause_facts
            .get(&operation_clause::operation_clause_key(clause))?;
        Some((facts.source.as_ref()?, facts.text.as_ref()))
    }

    /// The raw source document that declared a source-owned name.
    pub fn source_owner(
        &self,
        declaration: &str,
    ) -> Option<&fsl_foundation::source::provenance::RawSourceRef> {
        self.source_owners.get(declaration)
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

    /// Lend the original expression captures reached in this function body.
    #[implements("FR-531-AC-85")]
    pub fn function_body_locations<B: SourceUseBudget>(
        &self,
        function: usize,
        budget: &mut B,
    ) -> Result<SourceUseLocations<'_>, SourceUseRefusal<B::Error>> {
        self.use_captures
            .body_locations(&self.occurrences, function, budget)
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
    ) -> Result<ExpressionRecord, SemanticCheckRefusal> {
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
    ) -> Result<ExpressionRecord, SemanticCheckRefusal> {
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
    ) -> Result<ExpressionRecord, SemanticCheckRefusal> {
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
    ) -> Result<ExpressionRecord, SemanticCheckRefusal> {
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

    #[implements("FSpec-FR-143-AC-6")]
    fn check_clause_expression_inner(
        &self,
        parameters: Vec<(String, ValueType)>,
        expression: &Expression,
        clause_kind: ClauseKind,
        mode: CheckMode,
        limits: CheckingLimits,
        target: ClauseExpressionTarget<'_>,
    ) -> Result<ExpressionRecord, SemanticCheckRefusal> {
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
        let mut exec = stage_exec::StageExec::roomy();
        let mut diagnostics = crate::family::DiagnosticSink::default();
        let mut scopes = crate::family::ScopeStack::default();
        let stage_limits = crate::family::FamilyContractStageLimits {
            input_bytes: limits.input_bytes(),
            node_count: limits.nodes(),
        };
        let mut cx = crate::family::CheckContext::new(
            &self.scope,
            stage_limits,
            &mut exec,
            &mut diagnostics,
            &mut scopes,
        );
        let mut typer = typer.with_context(cx.reborrow(&self.scope));
        typer.include_formed_units(&self.evaluation_units, &location)?;
        if let Err(refusal) = bind_parameters(&mut typer, &parameters, &location) {
            fn contains_composite_key(
                value_type: &ValueType,
                missing: &str,
                exact: exact_ops::Exact<'_>,
            ) -> Result<bool, filament_exact::Stop> {
                let mut pending = Vec::new();
                if pending.try_reserve(1).is_err() {
                    return Ok(false);
                }
                pending.push(value_type);
                while let Some(value_type) = pending.pop() {
                    match value_type {
                        ValueType::Composite(key) if exact.key_text(key)? == missing => {
                            return Ok(true);
                        }
                        ValueType::Option(payload) => {
                            if pending.try_reserve(1).is_err() {
                                return Ok(false);
                            }
                            pending.push(payload);
                        }
                        ValueType::Collection(collection) => {
                            if pending.try_reserve(1).is_err() {
                                return Ok(false);
                            }
                            pending.push(collection.element());
                        }
                        ValueType::Map(map) => {
                            if pending.try_reserve(2).is_err() {
                                return Ok(false);
                            }
                            pending.push(map.key());
                            pending.push(map.values());
                        }
                        _ => {}
                    }
                }
                Ok(false)
            }
            // This entry point accepts kernel `ValueType` handles from its
            // caller, not source type spellings. A composite handle from a
            // different package has no name in this graph; reporting its
            // opaque key as `MissingName` leaks an internal identity and
            // disagrees with the typed-expression boundary's type-mismatch
            // contract.
            let exact = exact_ops::Exact::new(typer.bounds(), typer.storage());
            let mut foreign_composite = false;
            if let CheckCause::MissingName(missing) = refusal.cause.as_ref() {
                for (_, value_type) in &parameters {
                    if contains_composite_key(value_type, missing, exact)
                        .map_err(|stop| stage_exec::stop_refusal(&location, &stop))?
                    {
                        foreign_composite = true;
                        break;
                    }
                }
            }
            if foreign_composite {
                return Err(SemanticCheckRefusal::ill_typed(
                    &location,
                    filament_exact::IllTypedCause::TypeMismatch,
                ));
            }
            return Err(refusal);
        }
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
            self.checked.dispatch_tables(),
            &self.scope.dispatch_operations,
            exact_ops::Exact::new(typer.bounds(), typer.storage()),
        )
        .with_source_facts(&self.scope.facts)
        .with_check_mode(mode)
        .check(root.root())?;
        let formed_units = typer
            .identify_formed_units()
            .map_err(|stop| stage_exec::stop_refusal(&location, &stop))?
            .map_err(|identity| SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::Identity(identity)),
            })?;
        Ok(filament_checked::construct::expression_record(
            self.checked.identity().clone(),
            filament_checked::construct::checked_expression(parameters, root, slots, formed_units),
            limits,
        ))
    }

    /// The source artifact identity of the kept operation clause, when
    /// supplied.
    #[implements("FR-103-AC-13")]
    pub fn operation_clause_artifact(&self, clause: &CheckedOperationClause) -> Option<&str> {
        self.operation_clause_facts
            .get(&operation_clause::operation_clause_key(clause))?
            .artifact
            .as_deref()
    }

    /// The kept operation clause's authored coordinates, when supplied.
    #[implements("FR-103-AC-13")]
    pub fn operation_clause_span(
        &self,
        clause: &CheckedOperationClause,
    ) -> Option<fsl_foundation::SourceCoordinates> {
        self.operation_clause_facts
            .get(&operation_clause::operation_clause_key(clause))?
            .span
    }

    fn state_clause_facts_of(
        &self,
        clause: &CheckedStateClause,
    ) -> Option<&source_facts::StateClauseFacts> {
        self.state_clause_facts
            .get(&(clause.identity().clone(), clause.claim().clone()))
    }

    /// The span of the whole declaration of `clause`, from its first keyword
    /// to its closing byte (FSpec FR-322 "Clause declaration regions"), when
    /// the checker recorded one.
    pub fn state_clause_declaration_span(
        &self,
        clause: &CheckedStateClause,
    ) -> Option<fsl_foundation::Span> {
        self.state_clause_facts_of(clause)
            .map(|facts| facts.spans.declaration)
    }

    /// Whether `clause` has a package clause node. A presence-only
    /// postcondition remains its original presence-read expression (CW-05),
    /// as the original timed conjunct classifier retained it. A clause the
    /// checker recorded no facts for has one.
    #[implements("FSpec-FR-322-AC-267")]
    pub fn state_clause_has_package_node(&self, clause: &CheckedStateClause) -> bool {
        self.state_clause_facts_of(clause)
            .is_none_or(|facts| !facts.presence_only)
    }

    /// What the checker keeps beside each state-graph claim, in the order of
    /// [`Self::state_graph_claims`].
    pub fn state_graph_claim_facts(&self) -> &[source_facts::StateGraphClaimFacts] {
        &self.state_graph_claim_facts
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

    /// FR-186: the FSL-only facts of the probabilistic claims, by the claim's
    /// index in [`Self::probabilistic_model`].
    pub fn probabilistic_facts(&self) -> &source_facts::ProbabilisticModelFacts {
        &self.probabilistic_facts
    }

    /// The spans of the declarations of [`Self::task_sets`], by the position
    /// of each record in its collection.
    pub fn task_set_facts(&self) -> &source_facts::TaskSetFacts {
        &self.task_set_facts
    }

    fn type_invariant_facts_of(
        &self,
        invariant: &filament_checked::model::type_invariant::CheckedTypeInvariant,
    ) -> Option<&type_invariant::TypeInvariantFacts> {
        self.type_invariant_facts
            .get(&(invariant.clause().clone(), invariant.owner().clone()))
    }

    /// The clause's original identity in its owner's selected document.
    pub fn type_invariant_clause_id(
        &self,
        invariant: &filament_checked::model::type_invariant::CheckedTypeInvariant,
    ) -> Option<&str> {
        self.type_invariant_facts_of(invariant)?
            .clause_id
            .as_deref()
    }

    /// The graph nodes the clause was lowered to, when the shared carrier
    /// holds it.
    pub fn type_invariant_lowered(
        &self,
        invariant: &filament_checked::model::type_invariant::CheckedTypeInvariant,
    ) -> Option<&type_invariant::LoweredTypeInvariant> {
        self.type_invariant_facts_of(invariant)?.lowered.as_ref()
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

    /// FR-450: the exact checked value type of an effective selected-model
    /// field or recursive record member.
    pub fn source_value_member_node(
        &self,
        owner: &filament_exact::NodeKey,
        member: &str,
    ) -> Option<&filament_exact::NodeKey> {
        self.source_value_member_nodes
            .get(&(owner.clone(), member.to_owned()))
    }

    /// The retained effective record members for one selected model value.
    pub fn source_value_members(
        &self,
        owner: &filament_exact::NodeKey,
    ) -> Option<Vec<(String, filament_exact::NodeKey)>> {
        let members = self
            .source_value_member_nodes
            .iter()
            .filter(|((held, _), _)| held == owner)
            .map(|((_, name), node)| (name.clone(), node.clone()))
            .collect::<Vec<_>>();
        (!members.is_empty()).then_some(members)
    }

    /// FR-367 "Member entries": the authored members of the source record,
    /// tuple or union `key` when it holds a clock directly.
    pub fn source_clock_members(
        &self,
        key: &filament_exact::NodeKey,
    ) -> Option<&SourceClockMembers> {
        self.source_clock_members.get(key)
    }

    /// What the checker keeps beside the timed model at `index` of
    /// [`Self::timed_models`].
    pub fn timed_model_facts(&self) -> &[source_facts::TimedModelFacts] {
        &self.timed_model_facts
    }

    /// FR-230: the checked timed model of the model alias `model`; `None`
    /// when several packages are timed under it (use
    /// [`Self::timed_model_in`]).
    pub fn timed_model(
        &self,
        model: &str,
    ) -> Option<&filament_checked::model::timed::CheckedTimedModel> {
        let mut found = self
            .checked
            .timed_models()
            .iter()
            .filter(|timed| timed.model() == model);
        let only = found.next()?;
        found.next().is_none().then_some(only)
    }

    /// FR-230, FR-480-AC-22: the checked timed model of the model alias
    /// `model` on the package `package`.
    #[implements("FR-480-AC-22")]
    pub fn timed_model_in(
        &self,
        model: &str,
        package: &str,
    ) -> Option<&filament_checked::model::timed::CheckedTimedModel> {
        self.checked
            .timed_models()
            .iter()
            .find(|timed| timed.model() == model && timed.model_node().package() == package)
    }

    /// FR-124: the intended terminal states of the model `alias`; `None` when
    /// no selected model has that alias, or when several packages are
    /// selected under it (use [`Self::terminal_in`]).
    pub fn terminal(
        &self,
        alias: &str,
    ) -> Option<&filament_checked::model::terminal::CheckedTerminal> {
        let mut found = self
            .checked
            .terminals()
            .iter()
            .filter(|terminal| terminal.model() == alias);
        let only = found.next()?;
        found.next().is_none().then_some(only)
    }

    /// FR-124, FR-480-AC-22: the intended terminal states of the model
    /// `alias` on the package `package`.
    #[implements("FR-480-AC-22")]
    pub fn terminal_in(
        &self,
        alias: &str,
        package: &str,
    ) -> Option<&filament_checked::model::terminal::CheckedTerminal> {
        self.checked
            .terminals()
            .iter()
            .find(|terminal| terminal.model() == alias && terminal.package() == package)
    }

    /// FR-135 to FR-137: the FSL-only facts of each checked refinement,
    /// index-aligned with [`Self::refinements`].
    pub fn refinement_facts(&self) -> &[source_facts::RefinementFacts] {
        &self.refinement_facts
    }

    /// FR-113: the FSL-only facts of each checked protocol, index-aligned
    /// with [`Self::protocols`].
    pub fn protocol_facts(&self) -> &[source_facts::ProtocolFacts] {
        &self.protocol_facts
    }

    /// What the checker keeps beside each emitted hyper clause, in the order
    /// of [`Self::hyper_clauses`].
    pub fn hyper_clause_facts(&self) -> &[source_facts::HyperClauseFacts] {
        &self.hyper_clause_facts
    }

    /// FR-898: every emitted finite trace-set hyper clause, in declaration
    /// order, each with its `claim` occurrence.
    pub fn finite_hyper_clauses(&self) -> &[hyper_clause::CheckedFiniteHyperClause] {
        &self.finite_hyper_nodes
    }

    /// FR-898: the checked finite-hyper body as a standalone expression
    /// owned by this graph, ready for one tuple's field values, copied under
    /// `bounds` and `storage`. `Ok(None)` when no finite hyper clause is
    /// named `name`.
    ///
    /// # Errors
    ///
    /// The [`filament_exact::Stop`] of the copy.
    pub fn finite_hyper_expression(
        &self,
        name: &str,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<ExpressionRecord>, filament_exact::Stop> {
        let Some(clause) = self
            .finite_hyper_nodes
            .iter()
            .find(|clause| clause.name() == name)
        else {
            return Ok(None);
        };
        let exact = exact_ops::Exact::new(bounds, storage);
        Ok(Some(filament_checked::construct::expression_record(
            self.checked.identity().clone(),
            filament_checked::construct::checked_expression(
                declaration_copy::parameters(clause.body_parameters(), bounds, storage)?,
                source_facts::copy_body(clause.typed_body(), exact)?,
                clause.body_slots(),
                self.evaluation_units.checked_copy(bounds, storage)?,
            ),
            self.checked.effective_limits(),
        )))
    }

    /// What the checker keeps beside each step relation, in the order of
    /// [`Self::step_relations`].
    pub fn step_relation_facts(&self) -> &[source_facts::RelationFacts] {
        &self.step_relation_facts
    }

    /// What the checker keeps beside each emitted temporal clause, in the
    /// order of [`Self::temporal_clauses`].
    pub fn temporal_clause_facts(&self) -> &[source_facts::TemporalClauseFacts] {
        &self.temporal_clause_facts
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
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 1 << 30);
        let exact = exact_ops::Exact::new(&bounds, &storage);
        let node = &self.checked.temporal_clauses()[clause];
        let (guard, slots) = node.guard().expect("a guarded clause");
        let filament_checked::node::NodeKind::Connective(
            filament_checked::node::Connective::And,
            _,
            _,
            right,
        ) = *guard.root().kind()
        else {
            panic!("the guard is a conjunction");
        };
        let cut = self
            .scope
            .facts
            .cut_back_to(guard, right, exact)
            .expect("the guard copies within the fixture limits");
        let slotted = |(body, slots): &(filament_checked::node::CheckedBody, usize)| {
            (
                body.checked_copy(&bounds, &storage)
                    .expect("a body copies within the fixture limits"),
                *slots,
            )
        };
        let rebuilt = filament_checked::construct::checked_temporal_clause_node(
            node.clause()
                .checked_copy(&bounds, &storage)
                .expect("the clause copies within the fixture limits"),
            node.identity().clone(),
            node.claim().clone(),
            node.over().clone(),
            node.formula_nodes().to_vec(),
            node.conditions()
                .iter()
                .map(|(index, condition)| (*index, slotted(condition)))
                .collect(),
            node.aggregates()
                .iter()
                .map(|(index, aggregate)| {
                    (
                        *index,
                        aggregate
                            .checked_copy(&bounds, &storage)
                            .expect("the aggregates copy within the fixture limits"),
                    )
                })
                .collect(),
            Some((cut, slots)),
            node.captures().iter().map(slotted).collect(),
        );
        let mut rebuilt = Some(rebuilt);
        let mut clauses = Vec::with_capacity(self.checked.temporal_clauses().len());
        for (index, other) in self.checked.temporal_clauses().iter().enumerate() {
            clauses.push(match (index == clause, rebuilt.take()) {
                (true, Some(replacement)) => replacement,
                (_, taken) => {
                    rebuilt = taken;
                    other
                        .checked_copy(&bounds, &storage)
                        .expect("a clause copies within the fixture limits")
                }
            });
        }
        self.checked = std::sync::Arc::new(filament_checked::construct::replace_temporal_clauses(
            &self.checked,
            clauses,
        ));
    }

    /// FR-383: typed refusals attributed to individual protocol declarations.
    pub fn protocol_refusals(&self) -> &[ProtocolCheckRefusal] {
        self.protocol_refusals.as_slice()
    }

    /// Unit-level state-clause refusals preserved by the protocol
    /// continuation check. Ordinary check operations still return these as
    /// primary refusals.
    pub fn unit_refusals(&self) -> &[SemanticCheckRefusal] {
        self.unit_refusals.as_slice()
    }

    /// Retain each unit refusal's original source, in check order.
    pub fn retained_unit_refusals(&self) -> impl Iterator<Item = RetainedCheckRefusal> {
        let source = std::sync::Arc::clone(&self.unit_refusals);
        (0..source.len()).filter_map(move |index| {
            RetainedCheckRefusal::unit(std::sync::Arc::clone(&source), index)
        })
    }

    /// Retain one protocol's original refusals, in check order.
    pub fn retained_protocol_refusals(
        &self,
        declaration: &str,
    ) -> impl Iterator<Item = RetainedCheckRefusal> {
        let source = std::sync::Arc::clone(&self.protocol_refusals);
        let selected = source
            .iter()
            .position(|refusal| refusal.declaration == declaration);
        selected.into_iter().flat_map(move |protocol| {
            let source = std::sync::Arc::clone(&source);
            (0..source[protocol].refusals.len()).filter_map(move |index| {
                RetainedCheckRefusal::protocol(std::sync::Arc::clone(&source), protocol, index)
            })
        })
    }

    /// Transform unit refusals before any retained source handle escapes.
    ///
    /// A shared source returns the unchanged graph without invoking `map`.
    #[expect(
        clippy::result_large_err,
        reason = "return the unchanged graph when shared ownership prevents in-place mapping"
    )]
    #[implements("FR-356-AC-14")]
    pub fn try_map_unit_refusals(
        mut self,
        map: impl FnOnce(Vec<SemanticCheckRefusal>) -> (Vec<SemanticCheckRefusal>, Option<SourceRegion>),
    ) -> Result<Self, Self> {
        let Some(refusals) = std::sync::Arc::get_mut(&mut self.unit_refusals) else {
            return Err(self);
        };
        let (mapped, region) = map(std::mem::take(refusals));
        *refusals = mapped;
        self.unit_refusal_region = region;
        Ok(self)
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
            self.unit_refusals = std::sync::Arc::new(refusals);
            self.unit_refusal_region = region;
        }
        self
    }

    /// FR-383: protocol names in declaration order, including refused ones.
    pub fn protocol_order(&self) -> &[String] {
        &self.protocol_order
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
        let object = self.checked.model_owners(model.as_str())?.get(object)?;
        Some(filament_checked::construct::operation_selection(
            object.clone(),
            operation.clone(),
        ))
    }

    /// [`Self::resolve_operation`] over the unit's own source object types
    /// (FR-569), which are written without a model alias.
    pub fn resolve_source_operation(
        &self,
        object: &Identifier,
        operation: &Identifier,
    ) -> Option<OperationSelection> {
        let object = self
            .checked
            .model_owners(source_model::ALIAS)?
            .get(object)?;
        Some(filament_checked::construct::operation_selection(
            object.clone(),
            operation.clone(),
        ))
    }

    /// The checked anchor of the operation named by `object` and
    /// `operation_name` in this unit's source model, when a clause or attempt
    /// admitted one. The caller supplies the checked declaration key and the
    /// operation name retained by its source package record. The
    /// operation is resolved under `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// The [`filament_exact::Stop`] of the resolution.
    pub fn source_operation_anchor(
        &self,
        object: &filament_checked::key::DeclarationKey,
        operation_name: &str,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<filament_exact::NodeKey>, filament_exact::Stop> {
        let Some(context) = self.checked.owner_types().get(object) else {
            return Ok(None);
        };
        let filament_checked::model::operation::OperationLookup::Declared {
            declaring,
            operation,
        } = self.scope.operations().resolve(
            self.scope.types(),
            context.clone(),
            operation_name,
            bounds,
            storage,
        )?
        else {
            return Ok(None);
        };
        Ok(self
            .checked
            .operation_frames()
            .iter()
            .find(|frame| {
                frame.operation().declaring() == &declaring
                    && frame.operation().declaration().name() == operation.name()
            })
            .map(CheckedOperationFrame::anchor))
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
        self.checked
            .model_owners(model.as_str())?
            .iter()
            .find_map(|(artifact, declaration)| {
                (self.checked.owner_types().get(declaration) == Some(&declaring))
                    .then_some(artifact)
            })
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
            .checked
            .model_objects(model.as_str())
            .and_then(|objects| objects.get(object))
            .and_then(|declaration| self.checked.object_types().get(declaration))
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
            .checked
            .object_types()
            .iter()
            .find_map(|(declaration, id)| (id == &declaring).then_some(declaration))
            .and_then(|declaration| self.checked.object_nodes().get(declaration))
            .ok_or_else(|| fault("declaring-type-has-a-model-node"))?;
        let position = self
            .checked()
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
        let Some(domain) = self.checked.population_domain(model.as_str(), population) else {
            return Ok(None);
        };
        self.population_key(domain.clone()).map(Some)
    }

    /// ADR-012 §15.7: the domain key of `domain`, a population a checked
    /// clause ranges over ([`TemporalClaim::populations`]): the one key
    /// [`Self::population_domain`] and a requirement record build.
    pub fn population_key(
        &self,
        domain: PopulationDomain,
    ) -> Result<
        filament_semantic_value::bound::DomainKey,
        filament_semantic_value::catalog::InternalFault,
    > {
        population_domain_key(
            self.checked.object_types(),
            self.checked.object_nodes(),
            domain,
        )
    }

    /// FR-115: the frame of the operation `selection` names, and its owner's
    /// identity. The operation resolves in the owner's
    /// effective view exactly as FR-104's Resolution resolves a clause's
    /// operation (`OperationTable::resolve`), so an inherited operation
    /// yields its declaring type's frame. `None` when the operation
    /// resolves to no single operation, or no clause, attempt, template, or
    /// abstraction binding of this unit names it (the package then holds no
    /// frame node for it, FR-105).
    ///
    /// Only [`Self::resolve_operation`] builds a selection; a formatted name
    /// does not select:
    /// ```compile_fail,E0308
    /// # fn select(graph: &fsl_semantics_check::check::SourceCheckedGraph) {
    /// graph.operation_frame(&format!("Config::ConfigVersion::attemptUpdate"));
    /// # }
    /// ```
    ///
    /// The operation is resolved under `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// The [`filament_exact::Stop`] of the resolution.
    pub fn operation_frame(
        &self,
        selection: &OperationSelection,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<(filament_exact::EffectiveId, &CheckedOperationFrame)>, filament_exact::Stop>
    {
        let Some(context) = self.checked.owner_types().get(selection.object()) else {
            return Ok(None);
        };
        let filament_checked::model::operation::OperationLookup::Declared {
            declaring,
            operation,
        } = self.scope.operations().resolve(
            self.scope.types(),
            context.clone(),
            selection.operation().as_str(),
            bounds,
            storage,
        )?
        else {
            return Ok(None);
        };
        Ok(self
            .checked
            .operation_frames()
            .iter()
            .find(|frame| {
                frame.operation().declaring() == &declaring
                    && frame.operation().declaration().name() == operation.name()
            })
            .map(|frame| (context.clone(), frame)))
    }

    /// FR-116: whether the operation `selection` names resolves to no single
    /// operation because two supertypes of its owner expose that name
    /// and neither is more derived than the other (FSpec FR-342
    /// `ambiguous_declaration`). The operation is resolved under `bounds`
    /// and `storage`.
    ///
    /// # Errors
    ///
    /// The [`filament_exact::Stop`] of the resolution.
    pub fn operation_is_ambiguous(
        &self,
        selection: &OperationSelection,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<bool, filament_exact::Stop> {
        let Some(context) = self.checked.owner_types().get(selection.object()) else {
            return Ok(false);
        };
        Ok(matches!(
            self.scope.operations().resolve(
                self.scope.types(),
                context.clone(),
                selection.operation().as_str(),
                bounds,
                storage,
            )?,
            filament_checked::model::operation::OperationLookup::Ambiguous(_)
        ))
    }

    /// FSpec FR-485 "Forms": the operation frame whose
    /// `state`/`operation_anchor` node identity is `anchor`, the node a
    /// `frame` item's claim names.
    pub fn operation_frame_by_anchor(
        &self,
        anchor: filament_exact::NodeKey,
    ) -> Option<&CheckedOperationFrame> {
        self.checked
            .operation_frames()
            .iter()
            .find(|operation| operation.anchor() == anchor)
    }

    /// The `state`/`operation_anchor` node of the operation `name` that
    /// `declaring` declares, when a clause or attempt of the unit names it.
    pub fn operation_anchor_of(
        &self,
        declaring: filament_exact::EffectiveId,
        name: &str,
    ) -> Option<filament_exact::NodeKey> {
        self.checked
            .operation_frames()
            .iter()
            .find(|frame| {
                frame.operation().declaring() == &declaring
                    && frame.operation().declaration().name() == name
            })
            .map(|frame| frame.anchor().clone())
    }

    /// The first function named `name`, with its signature.
    fn function(
        &self,
        name: &str,
    ) -> Option<(
        &Signature,
        &filament_checked::model::function::CheckedFunction,
    )> {
        self.function_at(self.functions.signatures.position(name)?)
    }

    /// The function at `index`, with its signature.
    fn function_at(
        &self,
        index: usize,
    ) -> Option<(
        &Signature,
        &filament_checked::model::function::CheckedFunction,
    )> {
        Some((
            self.functions.signatures.as_slice().get(index)?,
            self.checked.functions().functions().get(index)?,
        ))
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
            .map(|(_, function)| function.body().root().dereferences())
    }

    /// The `convert` losses of a function body, or `None` for an undeclared
    /// name.
    pub fn losses(&self, function: &str) -> Option<Vec<CollectionLoss>> {
        self.function(function)
            .map(|(_, function)| function.body().root().losses())
    }

    /// FR-065-AC-2: `name`'s checked identity, minted once at `check` and
    /// unchanged by anything else in the package. `None` for an undeclared
    /// name.
    pub fn function_identity(&self, name: &str) -> Option<filament_exact::NodeKey> {
        self.function(name)
            .map(|(_, function)| function.identity().clone())
    }

    /// ADR-013 O-07: every occurrence `check` recorded, as (node, origin,
    /// location), ascending by node and role, each role in ordinal order.
    /// FR-093: every lowered node has at least one. The nodes are ordered
    /// under `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// The [`filament_exact::Stop`] of the ordering.
    pub fn occurrences(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<
        impl Iterator<Item = (filament_exact::NodeKey, filament_exact::Origin, &Location)>,
        filament_exact::Stop,
    > {
        self.occurrences
            .iter(exact_ops::Exact::new(bounds, storage))
    }

    /// This package's requirement records (ADR-012 §13.5, ADR-011 E7): one
    /// per claim site, keyed by the site's occurrence key, in the request
    /// order. `fsl-route`'s request builder reads these from the
    /// in-process `CheckedPackage` through `CheckedPackage::checker_record().
    /// requirements()`.
    pub fn requirements(&self) -> &RequirementMap {
        &self.requirements
    }

    /// One checked function's structural identity by its dispatch-table index.
    pub fn function_identity_at(&self, index: usize) -> Option<filament_exact::NodeKey> {
        self.function_at(index)
            .map(|(_, function)| function.identity().clone())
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
        self.function_at(position)
            .map(|(signature, _)| (position, signature))
            .filter(|(_, signature)| signature.callable_by_name)
    }

    /// The scope every declared name resolves against -- the accessor
    /// `value::expression::CheckedPackageEvaluation::evaluate` passes through
    /// to the evaluator.
    pub fn scope(&self) -> &Scope {
        &self.scope
    }

    /// The read-only node facts typing attached to this unit's checked
    /// bodies (FR-400): the surface-spelling data a checked node does not
    /// carry itself, such as an aggregate's written type argument alias.
    pub fn source_facts(&self) -> &source_facts::SourceFactsCell {
        &self.scope.facts
    }
}

/// FR-096: the sites a protocol's nodes are located at. Each capture binder
/// resolves to the span of its name and its initializer, like the activation
/// guard, to its own expression tree. Each `run` control
/// and the `finish` node resolve to the span of their declared name, and the
/// `finish` constraint's expression tree to its own spans.
fn register_protocol_sites(
    protocol: &fsl_forms::ProtocolDeclarationForm,
    checked: &protocol_clause::ProtocolDraft,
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
    for control in checked.controls.controls() {
        if let Some(declaration) = protocol.declarations.get(control.node().index()) {
            type_spans.insert(
                protocol_site(name, ProtocolSite::Control(control.path())),
                declaration.name.span,
            );
            for end in declaration.related.iter().flat_map(|related| &related.ends) {
                if let Some(span) = protocol_slots::decision_span(end) {
                    site_spans.insert(
                        protocol_site(name, ProtocolSite::Related(control.path(), span)),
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
        if let Some(control) =
            checked
                .controls
                .control(filament_checked::model::protocol::ProtocolNodeId::new(
                    body.owner,
                ))
        {
            site_spans.insert(
                protocol_site(name, ProtocolSite::ControlBody(control.path())),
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
            .control(filament_checked::model::protocol::ProtocolNodeId::new(node))
        else {
            continue;
        };
        for entry in entries {
            if let Some(span) = protocol_slots::decision_span(entry) {
                site_spans.insert(
                    protocol_site(name, ProtocolSite::Decision(control.path(), span)),
                    entry.spans.clone(),
                );
            }
        }
    }
    for choice in &protocol.choices {
        let Some(control) =
            checked
                .controls
                .control(filament_checked::model::protocol::ProtocolNodeId::new(
                    choice.declaration,
                ))
        else {
            continue;
        };
        for case in &choice.cases {
            site_spans.insert(
                protocol_site(
                    name,
                    ProtocolSite::CaseGuard(control.path(), &case.name.name),
                ),
                case.guard.spans.clone(),
            );
        }
    }
    let Some((finish, finish_name)) = &checked.finish else {
        return;
    };
    if let Some(declaration) = protocol.declarations.get(finish.index()) {
        type_spans.insert(
            protocol_site(name, ProtocolSite::Finish(finish_name)),
            declaration.name.span,
        );
    }
    if let Some(body) = protocol
        .bodies
        .iter()
        .find(|body| body.owner == finish.index())
    {
        site_spans.insert(
            protocol_site(name, ProtocolSite::FinishBody(finish_name)),
            body.expression.spans.clone(),
        );
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
include!("check_tests.rs");
