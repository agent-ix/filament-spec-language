// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete-V1 value expressions and total pure functions (FR-145, FR-146).
//!
//! [`fsl_semantics::PackageDeclarations::check`] resolves names, types every
//! body and measure, checks every definedness obligation on a reachable
//! path and the `decreases` obligations of every recursive component, all
//! before any dispatch -- that checking-stage logic lives in the layer-3
//! [`fsl_semantics::check`] module (ADR-011 §7.3 M-5, FR-068). This module
//! is what remains at layer 5 (S6a): [`CheckedPackage::call`] and
//! [`CheckedPackage::evaluate`] run already-checked code under an
//! [`EvalContext`], reaching `check`'s checked-output state only
//! through its public accessors, never through a private field (US-009).

pub(crate) use bare::evaluate_bare_history_update;
pub(crate) use bare::{
    evaluate_model_capture_with_rows, evaluate_model_guard_for_use_with_rows,
    evaluate_model_holds_for_use_with_rows,
};

use filament_checked::model::expression::ExpressionRecord;
use filament_checked::node::{NodeKind, Visit};
use fsl_foundation::QualifiedName;
mod application_observation;
use application_observation::ApplicationObserver;
pub use application_observation::{ApplicationObservation, ApplicationObservationOptions};
mod bare;
pub use bare::selected_parameters as reader_callable_parameters;
mod population;
pub(crate) use bare::call_prepared_package_function;
pub use bare::call_prepared_package_function_with_run;
pub(crate) use bare::evaluate_hyper_holds_with_component_bindings as evaluate_bare_hyper_holds_with_component_bindings;
pub(crate) use bare::evaluate_join_predicate as evaluate_bare_join_predicate;
pub(crate) use bare::evaluate_prepared_package_join_with_points_diagnostic;
pub(crate) use bare::evaluate_state_clause_with_types_and_session;
#[cfg(feature = "test-support")]
pub use bare::funded_state::evaluate_funded_state_clause;
pub(crate) use bare::{
    evaluate_model_capture as evaluate_bare_model_capture, evaluate_model_holds_for_use_with_types,
    evaluate_model_holds_with_types, evaluate_model_relation_tuple,
};
pub(crate) use evaluate::reader_source::package_node_reads_diagnostic;
pub(crate) use evaluate::reader_source::package_operation_footprint_diagnostic;
pub(crate) use evaluate::reader_source::package_operation_footprint_diagnostic_selecting;
pub(crate) use population::temporal_population_refusal;
mod causes;
pub use causes::{
    ClockOriginUnavailable, HistoryUnresolved, ModelQueryRefusal, NamedPopulationIncomplete,
    NavigationRefusal, NonintegralNarrowing, ObjectFieldIllTyped, OnlyNotOneCause,
    UnsupportedConstruct,
};
#[cfg(feature = "test-support")]
pub mod chain_oracle;
mod clause_set;
pub(crate) use clause_set::{
    evaluate_plan_clause_set, evaluate_policy as evaluate_clause_set_policy, ClauseHost,
    ClauseSetPolicy,
};
mod closure;
pub(super) mod collection_write;
mod diagnostic;
pub(crate) use diagnostic::PreparedDiagnosticPointOwner;
pub use diagnostic::PreparedDiagnosticPoints;
pub(crate) use diagnostic::PreparedDiagnosticSelection;
mod evaluate;
pub use evaluate::attribute_slot::{admitted_attribute_slot, AdmittedAttributeSlotError};
pub(crate) use evaluate::RowFieldRead;
pub use evaluate::{convert_exact_scalar, ScalarConversionStop};
mod family;
mod imported;
pub(crate) use imported::OperationClause;
pub(crate) mod action_frame;
#[cfg(test)]
mod native_frame_tests;
pub(super) mod post_targets;
mod protocol_slot;
pub(crate) mod record_targets;
mod s6a;
mod slot_admission;
mod slot_supply;
pub use slot_admission::object_environment_refusal;
use slot_supply::SourceView;
mod value_invariants;

use crate::context::EvalContext;
pub(crate) use bare::evaluate_bound_frame;
pub(crate) use bare::evaluate_generated_package_protocol_proof;
pub(crate) use bare::evaluate_generated_package_protocol_slot;
#[cfg(test)]
pub(crate) use bare::evaluate_owned_package_protocol_frame_diagnostic;
pub(crate) use bare::evaluate_owned_package_protocol_frame_with_points_diagnostic;
pub(crate) use bare::evaluate_prepared_package_state_clause_frame_with_points_diagnostic;
pub use bare::evaluate_selected_protocol_slot as bare_evaluate_selected_protocol_slot;
pub(crate) use bare::native_frame_keys_equal;
pub(crate) use bare::post_targets as bare_post_targets;
pub use bare::{
    evaluate_bare_expression, evaluate_bare_refinement_row,
    evaluate_bare_refinement_row_with_types, evaluate_bare_source_operation_clause,
    evaluate_bare_value_invariant_selection, BareSourceOperationEvaluationFailure,
    BareValueInvariantFailure,
};
pub use bare::{evaluate_frame as bare_evaluate_frame, PackageOperations, ProjectedReward};
pub(crate) use bare::{
    evaluate_probability_predicate as evaluate_bare_probability_predicate,
    evaluate_state_graph_predicate as evaluate_bare_state_graph_predicate,
    evaluate_terminal_predicate as evaluate_bare_terminal_predicate, selection_stop,
    StateGraphOver,
};
pub(crate) use evaluate::reader_source::{
    package_constraint_reads, package_guard_reads, package_node_reads, package_operation_footprint,
    package_slot_reads, package_term_reads, ProjectedClause,
};
use evaluate::{Machine, PreObservation, ReferenceOrigins};
use filament_checked::model::hyper::StepRead;
use filament_eval::{Registry, SessionLimits};
use filament_exact::{FieldValue, NodeKey, Outcome, SemanticStop, Stop, Value, ValueType};
use filament_semantic_value::admission::AdmissionRecord;
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::supplied_stop::{
    SuppliedCause, SuppliedLimits, SuppliedPhase, SuppliedRun, SuppliedStop,
};
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::SelfKind;
use ix_trace_rs::implements;
use s6a::{ReferenceEvaluation, S6aFamilyKind};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

pub(crate) use clause_set::evaluate_clause_set;
mod consequent;
pub use clause_set::{ClauseSetEntry, ClauseSetEvaluation, ClauseSetOutcome};
pub use closure::{PackageClosure, PackageTask};
pub use consequent::{
    ConsequentContext, ConsequentContextKind, ConsequentContextRef, ConsequentObservation,
    ConsequentObservationLimits, ConsequentObservationRefusal, ConsequentState, ObservedConsequent,
};
pub(crate) use evaluate::native_protocol_session_policy;
pub use evaluate::{convert_text_value, plan_is_step_sum, plan_reads_field, refusal_record};
pub use filament_semantic_value::value_path::{
    ObservationIdentity, RuntimeValuePath, ValuePathStep, ValuePathSubject,
};
pub use protocol_slot::{
    ProtocolReferenceOccurrence, ProtocolSlot, ProtocolSlotEvaluation, ProtocolSuppliedValue,
    ProtocolSupply, SuppliedValue,
};
pub use s6a::separation::{
    ClauseEvaluation, ClauseRead, ComparisonReport, InvocationBinding, InvocationIdentity,
    NativeClauseReport, Separation, SeparationStep, StopReport, WitnessClaim,
};
pub use value_invariants::{
    ValueInvariantEvaluation, ValueInvariantEvaluationFailure, ValueInvariantOutcome,
    ValueInvariantResult,
};

// `ExpressionRecord` is `check`'s own checked-output type; this module
// imports it from `fsl_semantics::check` and re-exports none of it (FR-068-AC-10 is
// retired: ADR-011 §7.2 forbids a root re-export of an item that
// moves to `fsl-semantics`). `CheckedPackage` (S4 in-process) is layer 4's
// own canonical type, imported from `fsl-package` and re-exported by none of
// this crate (FR-087-AC-9 as amended): callers name it at
// `fsl_package_base::CheckedPackage` and bring `CheckedPackageEvaluation` into
// scope to call it.
use filament_checked::model::hyper::CheckedModelRelation;
use filament_checked::CheckedNode;
use filament_eval::{
    BodyFailure, CallAdmissionFailure, CallAdmissionLocus, CallFailure, Evaluation, FamilyOutcome,
};
use filament_semantic_value::catalog::CatalogCode;
use fsl_package_base::CheckedPackage;

fn protocol_reference_failure(
    authority: &fsl_package_read::evaluation_view::AdmittedProtocolObservation<'_>,
    slot: usize,
    binder: NodeKey,
    failure: fsl_semantics::model::observation::AdmissionFailure,
) -> CallFailure {
    let (record, incomplete) = match failure {
        fsl_semantics::model::observation::AdmissionFailure::Refused(record) => (*record, false),
        fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => (*record, true),
        fsl_semantics::model::observation::AdmissionFailure::Fault(fault) => {
            return CallFailure::Fault(fault);
        }
        fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
            return bare::call_stop(slot, stop);
        }
        // Reference admission runs under no search bound and records no stop.
        fsl_semantics::model::observation::AdmissionFailure::Recorded(_) => {
            return CallFailure::Fault(InternalFault::new(
                "S6a",
                "protocol-reference-admission-stopped-with-only-a-record",
            ));
        }
    };
    let locus = match record.fields.get("population") {
        Some(population) if matches!(record.catalog.code(), "incomplete_population") => {
            match authority
                .environment()
                .population_node(&PopulationKey::decode(population.clone()))
            {
                Some(node) => CallAdmissionLocus::Population(node.clone()),
                None => {
                    return CallFailure::Fault(InternalFault::new(
                        "FR-390",
                        "admitted-population-record-has-checked-node",
                    ));
                }
            }
        }
        _ => CallAdmissionLocus::Binder(binder),
    };
    let failure = filament_eval::CallAdmissionRecord { record, locus };
    CallFailure::Admission(Box::new(if incomplete {
        CallAdmissionFailure::Incomplete(failure)
    } else {
        CallAdmissionFailure::Refused(failure)
    }))
}

pub(crate) fn unsupported_construct_failure(
    what: &'static str,
    locus: CallAdmissionLocus,
) -> CallFailure {
    CallFailure::Admission(Box::new(CallAdmissionFailure::Refused(
        filament_eval::CallAdmissionRecord {
            record: AdmissionRecord {
                catalog: CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                fields: std::collections::BTreeMap::from([("what", what.to_owned())]).into(),
                path: Vec::new(),
                kernel: None,
            },
            locus,
        },
    )))
}

fn occurrence_record(
    code: &'static str,
    cause: &'static str,
    path: Vec<filament_semantic_value::admission::PathStep>,
) -> AdmissionRecord {
    AdmissionRecord {
        catalog: CatalogCode::new(code, cause),
        fields: Default::default(),
        path,
        kernel: None,
    }
}

/// FR-390 "Typed projection admission": a reader-backed slot whose admitted
/// expression has no projection is refused `unknown_required_feature`/
/// `unsupported-feature` at its node, before evaluation and with no dispatch.
fn unsupported_projection(
    unsupported: &fsl_package_read::reader_protocol_projection::UnsupportedView,
) -> CallFailure {
    let (code, cause) = unsupported.catalog();
    let mut record = occurrence_record(code, cause, Vec::new());
    record
        .fields
        .insert("package", unsupported.package().to_owned());
    record.fields.insert("reason", unsupported.reason().name());
    let locus = match unsupported.locus().key() {
        Some(key) => CallAdmissionLocus::Node(key.clone()),
        None => CallAdmissionLocus::Package,
    };
    CallFailure::Admission(Box::new(CallAdmissionFailure::Refused(
        filament_eval::CallAdmissionRecord { record, locus },
    )))
}

/// FR-142 compound conversion evaluation: run a checked subtree in its
/// original frame, with the checked stage's retained formed-unit table.
/// `arguments` are the genuine values for the function's parameter slots;
/// the checked frame's `slots` count preserves local-slot addressing.
/// Callers admit bindings against the checked function before this evaluator
/// entry, as they do for ordinary checked function evaluation.
#[implements("FR-400-AC-2")]
pub fn evaluate_closed_with_frame(
    package: &CheckedPackage,
    node: filament_checked::CheckedNode<'_>,
    slots: usize,
    arguments: Vec<Value>,
    formed_units: &filament_checked::model::function::FormedUnits,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    let evaluator_node = node;
    let evaluator_formed_units = formed_units;
    let objects = ObjectEnvironment::default();
    Machine::new(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        &objects,
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_formed_units(evaluator_formed_units)
    .run(evaluator_node, slots, arguments)
}

/// FR-187 (ADR-024 PM-5): evaluate the reward `reward` of `package` on
/// `arguments`, one value per parameter of its operation in declared order.
/// A reward reads its operation's parameters alone, so the object
/// environment is empty.
pub fn evaluate_reward(
    package: &CheckedPackage,
    reward: &filament_checked::model::probabilistic::CheckedReward,
    arguments: Vec<Value>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    evaluate_reward_in_graph(package.checked(), reward, arguments, ctx)
}

/// Evaluate an S3 reward against its assembled checked graph (FR-185). This
/// is the graph-level half of `evaluate_reward`; it lets S3 call the same
/// S6a interpreter before S4 has built a `CheckedPackage`.
pub(super) fn evaluate_reward_in_graph(
    graph: &filament_checked::CheckedGraph,
    reward: &filament_checked::model::probabilistic::CheckedReward,
    arguments: Vec<Value>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    let objects = ObjectEnvironment::default();
    // No Clock declarations: with an empty object environment a place
    // reference is unavailable either way.
    Machine::new(
        graph.scope(),
        graph,
        None,
        &objects,
        ctx,
        graph.dispatch_tables(),
    )
    .run(reward.body().root(), reward.slots(), arguments)
}

/// The S6a reward evaluator supplied to every S3 check by the spine.
#[derive(Clone, Copy, Debug, Default)]
pub struct S6aRewardEvaluator;

impl fsl_semantics::model::reward::RewardEvaluator for S6aRewardEvaluator {
    #[implements("FR-090-AC-27")]
    fn evaluate(
        &self,
        graph: &filament_checked::CheckedGraph,
        reward: &filament_checked::model::probabilistic::CheckedReward,
        arguments: Vec<Value>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<
        Result<Value, fsl_semantics::model::reward::RewardEvaluationFailure>,
        filament_exact::StopRecord,
    > {
        use filament_eval::{FamilyOutcome, FamilyResult, StorageLimits};
        use filament_semantic_value::catalog::CatalogCode;
        use fsl_foundation::diagnostic::{kernel_refusal_record, refusal_record, Code};

        #[implements("FR-090-AC-27")]
        fn failure(
            diagnostic_code: Code,
            catalog: CatalogCode,
            fields: impl IntoIterator<Item = (&'static str, String)>,
        ) -> fsl_semantics::model::reward::RewardEvaluationFailure {
            fsl_semantics::model::reward::RewardEvaluationFailure {
                diagnostic_code,
                catalog,
                fields: fields.into_iter().collect(),
                semantic_incomplete: None,
            }
        }

        #[ix_trace_rs::string_edge]
        fn code(catalog: CatalogCode) -> Code {
            match catalog.code() {
                "ill_typed" => Code::IllTyped,
                "undefined_expression" => Code::UndefinedExpression,
                "stage_limit_exceeded" => Code::StageLimitExceeded,
                "invalid_probabilistic_model" => Code::InvalidProbabilisticModel,
                _ => Code::RuntimeInvariant,
            }
        }

        // A checking-stage reward is its own route root: the storage bound of
        // the caller's budget bounds both owners of the evaluation's context.
        let mut ctx = EvalContext::route_root(
            bounds,
            StorageLimits {
                pending_bytes: storage.bound(),
                builder_bytes: storage.bound(),
            },
            crate::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let Ok(evaluation) = evaluate_reward_in_graph(graph, reward, arguments, &mut ctx) else {
            return Ok(Err(failure(
                Code::RuntimeInvariant,
                CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                std::iter::empty::<(&'static str, String)>(),
            )));
        };
        // A kernel stop ends the evaluation as a stop, never as a finding.
        Ok(match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(value)) => Ok(value),
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                SemanticStop::Undefined(reason),
            ))) => Err(failure(
                Code::UndefinedExpression,
                CatalogCode::new("undefined_expression", "unproved-nonzero"),
                [("reason", format!("{reason:?}"))],
            )),
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                refusal,
            )))) => {
                let spelling =
                    fsl_foundation::diagnostic::Spelling::new(ctx.bounds(), ctx.builder());
                let record = match kernel_refusal_record(&refusal, None, &spelling) {
                    Ok(record) => record,
                    Err(stop) => match ctx.portable_stop(stop, None) {
                        Ok(record) => return Err(*record),
                        Err(_) => {
                            return Ok(Err(failure(
                                Code::RuntimeInvariant,
                                CatalogCode::new(
                                    "runtime_invariant",
                                    "established-invariant-broken",
                                ),
                                [(
                                    "reason",
                                    "kernel refusal projection produced a non-stop".into(),
                                )],
                            )))
                        }
                    },
                };
                let Some(record) = record else {
                    return Ok(Err(failure(
                        Code::RuntimeInvariant,
                        CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                        [("reason", format!("{refusal:?}"))],
                    )));
                };
                let catalog = record.code();
                Err(failure(
                    code(catalog),
                    catalog,
                    record
                        .fields()
                        .iter()
                        .map(|(key, value)| (*key, value.clone())),
                ))
            }
            FamilyOutcome::Evaluated(Outcome::Stopped(stop)) => {
                let at = ctx.stop_record(Some(&stop), None);
                if let Ok(record) = ctx.portable_stop(stop, Some(&at)) {
                    return Err(*record);
                }
                return Ok(Err(failure(
                    Code::RuntimeInvariant,
                    CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                    std::iter::empty::<(&'static str, String)>(),
                )));
            }
            FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) => {
                let record = cause.undefined_record();
                Err(failure(
                    Code::UndefinedExpression,
                    CatalogCode::new("undefined_expression", record.reason.as_str()),
                    record.fields,
                ))
            }
            FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) => {
                let Some(record) = refusal_record(cause.as_ref(), None) else {
                    return Ok(Err(failure(
                        Code::RuntimeInvariant,
                        CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                        [("reason", format!("{cause:?}"))],
                    )));
                };
                let catalog = record.code();
                Err(failure(
                    code(catalog),
                    catalog,
                    record
                        .fields()
                        .iter()
                        .map(|(key, value)| (*key, value.clone())),
                ))
            }
            FamilyOutcome::FamilyEvaluated(FamilyResult::Incomplete(cause)) => {
                let mut failure = failure(
                    Code::StageLimitExceeded,
                    cause.catalog_code(),
                    core::iter::empty(),
                );
                failure.semantic_incomplete =
                    Some(Box::new(crate::semantic_incomplete::snapshot(cause)));
                Err(failure)
            }
            #[cfg(seam_probe)]
            FamilyOutcome::__SeamProbe => unreachable!("probe outcome is not constructed"),
        })
    }
}

/// FR-124 (ADR-018 DL-1): evaluate the `terminal when` predicate
/// `predicate` of `package` for the object `self_object` of the state whose
/// objects are `current`, through the one clause evaluator (FR-107): the
/// predicate is checked as an invariant is, so every read observes
/// `current`.
pub fn evaluate_terminal_predicate(
    package: &CheckedPackage,
    predicate: &filament_checked::model::terminal::CheckedTerminalPredicate,
    current: &ObjectEnvironment,
    self_object: Option<filament_exact::ObjectReference>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    // An invariant's checked body reads no `pre(..)`, so every model read
    // observes `current` (FR-104).
    let reads = std::collections::BTreeMap::new();
    Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        current,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        ctx,
        package.checked().dispatch_tables(),
    )
    .run(
        predicate.body(),
        predicate.slots(),
        self_object.into_iter().map(Value::Reference).collect(),
    )
}

/// FR-140 (ADR-020 RM-7): evaluate one refinement row `row` of `package`
/// through the one clause evaluator (FR-107), as a value-typed body over the
/// observation whose objects are `current`. `bindings` fill the row's
/// parameters in order, `self` first. Like an invariant's, the row's checked
/// body reads no `pre(..)`, so every read observes `current`.
pub fn evaluate_refinement_row(
    package: &CheckedPackage,
    row: &filament_checked::model::refinement::CheckedRow,
    current: &ObjectEnvironment,
    bindings: Vec<Value>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    let reads = std::collections::BTreeMap::new();
    Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        current,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_enclosing_row(row.name())
    .run(row.body().root(), row.slots(), bindings)
}

/// FR-138 (ADR-020 AX-1): evaluate one history update `row` of `package`
/// through the one clause evaluator (FR-107), as a postcondition-kind body
/// over the step: its model reads observe `post`, except inside `pre(..)`,
/// where they observe `pre`, as the row's own `reads` say. `bindings` fill
/// the row's parameters in order, `self` (the receiver) first.
#[implements("FR-138-AC-11")]
pub fn evaluate_history_update(
    package: &CheckedPackage,
    row: &filament_checked::model::refinement::CheckedRow,
    (pre, post): (&ObjectEnvironment, &ObjectEnvironment),
    bindings: Vec<Value>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    let reads: std::collections::BTreeMap<_, _> = row
        .reads()
        .map(|(location, observation)| (location.clone(), observation))
        .collect();
    Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        post,
        PreObservation {
            pre_objects: Some(pre),
            reads: Some(&reads),
        },
        ctx,
        package.checked().dispatch_tables(),
    )
    .run(row.body().root(), row.slots(), bindings)
}

/// FR-179: evaluate a checked relation body over one transition per execution.
pub fn evaluate_model_relation(
    package: &CheckedPackage,
    relation: &CheckedModelRelation,
    arguments: Vec<Value>,
    pre_components: &[&ObjectEnvironment],
    post_components: &[&ObjectEnvironment],
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    let fault = |invariant| InternalFault::new("S6a", invariant);
    let count = relation.executions().len();
    if pre_components.len() != count || post_components.len() != count {
        return Err(fault("relation-binds-one-pre-and-post-state-per-execution"));
    }
    if arguments.len() != relation.parameters().len() {
        return Err(fault("relation-binds-one-value-per-execution-member"));
    }
    let Some(current) = post_components.first().copied() else {
        return Err(fault("relation-has-at-least-one-execution"));
    };
    let reads: std::collections::BTreeMap<_, _> = relation
        .component_reads()
        .iter()
        .map(|(location, (component, _))| (location.clone(), *component))
        .collect();
    let observations: std::collections::BTreeMap<_, _> = relation
        .component_reads()
        .iter()
        .map(|(location, (_, observation))| (location.clone(), *observation))
        .collect();
    Machine::new(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        current,
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_components(evaluate::ComponentReads {
        environments: post_components,
        pre_environments: Some(pre_components),
        reads: &reads,
        observations: Some(&observations),
    })
    .run(
        relation.body().root(),
        relation.parameters().len(),
        arguments,
    )
}

/// FR-179: bind checked execution members from a tuple of model transitions.
pub fn evaluate_model_relation_transitions(
    package: &CheckedPackage,
    relation: &CheckedModelRelation,
    transitions: &[&ModelTransition],
    results: &[Option<&str>],
    pre_components: &[&ObjectEnvironment],
    post_components: &[&ObjectEnvironment],
    ctx: &mut EvalContext<'_>,
) -> Result<ModelRelationEvaluation, InternalFault> {
    let executions: Vec<_> = relation
        .executions()
        .iter()
        .map(|execution| (execution.alias().to_owned(), execution.operation().clone()))
        .collect();
    let arguments = match bind_model_relation_transitions(
        &executions,
        relation.parameters(),
        transitions,
        results,
        ctx,
    ) {
        Ok(arguments) => arguments,
        Err(halt) => return halt.settle(),
    };
    let evaluation = evaluate_model_relation(
        package,
        relation,
        arguments,
        pre_components,
        post_components,
        ctx,
    )?;
    settle_model_relation_evaluation(evaluation)
}

/// Why binding a relation's transitions ended before the body ran: a broken
/// checked invariant, or the kernel stop of a bounded decode.
pub(crate) enum RelationBindHalt {
    /// A checked invariant the transitions break.
    Fault(InternalFault),
    /// The kernel stop a decode met.
    Stopped(fsl_foundation::stop_record::StopRecord),
    /// A native allocator failed while binding the transition relation.
    Allocation(usize),
}

impl From<InternalFault> for RelationBindHalt {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

impl From<Stop> for RelationBindHalt {
    fn from(stop: Stop) -> Self {
        match crate::simulation::ExpansionFailure::from_stop(stop) {
            crate::simulation::ExpansionFailure::Stopped(record) => Self::Stopped(record),
            crate::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                Self::Allocation(requested_bytes)
            }
            failure @ (crate::simulation::ExpansionFailure::Fault(_)
            | crate::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                let code = failure.catalog_code();
                Self::Fault(filament_semantic_value::catalog::InternalFault::new(
                    "model-relation",
                    code.cause(),
                ))
            }
        }
    }
}

impl RelationBindHalt {
    /// The relation evaluation a halted binding settles to: a stop leaves the
    /// relation undetermined, as a stop of its body does.
    pub(crate) fn settle(self) -> Result<ModelRelationEvaluation, InternalFault> {
        match self {
            Self::Fault(fault) => Err(fault),
            Self::Stopped(stop) => Ok(ModelRelationEvaluation::Undetermined(
                crate::simulation::model::ClauseOutcome::KernelStopped(stop),
            )),
            Self::Allocation(requested) => Ok(ModelRelationEvaluation::Undetermined(
                crate::simulation::model::ClauseOutcome::Allocation {
                    requested,
                    location: None,
                },
            )),
        }
    }
}

#[ix_trace_rs::string_edge]
pub(crate) fn bind_model_relation_transitions(
    executions: &[(String, filament_checked::model::operation::OperationKey)],
    parameters: &[(String, ValueType)],
    transitions: &[&ModelTransition],
    results: &[Option<&str>],
    ctx: &EvalContext<'_>,
) -> Result<Vec<Value>, RelationBindHalt> {
    let fault = |invariant| RelationBindHalt::Fault(InternalFault::new("S6a", invariant));
    if transitions.len() != executions.len() || results.len() != transitions.len() {
        return Err(fault(
            "relation-binds-one-transition-and-result-per-execution",
        ));
    }
    let mut arguments = Vec::with_capacity(parameters.len());
    let mut slot = 0;
    for (index, ((variable, operation), transition)) in
        executions.iter().zip(transitions).enumerate()
    {
        if transition.operation()
            != fsl_semantics::model::operation::operation_text(operation)
                .map_err(|_| fault("relation-operation-identity-encodes"))?
        {
            return Err(fault("relation-transition-matches-its-operation"));
        }
        let (self_name, _) = parameters
            .get(slot)
            .ok_or_else(|| fault("relation-has-a-self-binder-per-execution"))?;
        if self_name != &format!("{variable}.self") {
            return Err(fault("relation-self-binders-follow-execution-order"));
        }
        let receiver = match transition.receiver() {
            Some(text) => crate::simulation::model::encode::parse_reference(
                text,
                ctx.bounds(),
                ctx.builder(),
            )?,
            None => None,
        }
        .ok_or_else(|| fault("relation-transition-receiver-decodes"))?;
        arguments.push(Value::Reference(receiver));
        slot += 1;
        if parameters
            .get(slot)
            .is_some_and(|(name, _)| name == &format!("{variable}.result"))
        {
            let (_, result_type) = &parameters[slot];
            let result = match results[index] {
                Some(text) => crate::hyper::decode(text, result_type, ctx)?,
                None => None,
            };
            arguments.push(result.ok_or_else(|| fault("relation-transition-result-decodes"))?);
            slot += 1;
        }
        for text in transition.arguments() {
            let (name, value_type) = parameters
                .get(slot)
                .ok_or_else(|| fault("relation-transition-arguments-match-its-operation"))?;
            if !name.starts_with(&format!("{variable}.")) || name.ends_with(".self") {
                return Err(fault("relation-argument-binders-follow-execution-order"));
            }
            arguments.push(
                crate::hyper::decode(text, value_type, ctx)?
                    .ok_or_else(|| fault("relation-transition-argument-decodes"))?,
            );
            slot += 1;
        }
    }
    if slot != parameters.len() {
        return Err(fault("relation-binds-every-checked-execution-member"));
    }
    Ok(arguments)
}

#[implements("FR-1040-AC-13", "FR-262-AC-14")]
pub(crate) fn settle_model_relation_evaluation(
    evaluation: Evaluation,
) -> Result<ModelRelationEvaluation, InternalFault> {
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true))) => {
            Ok(ModelRelationEvaluation::Holds)
        }
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false))) => {
            Ok(ModelRelationEvaluation::Refuted)
        }
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
            undefined,
        )))) => Ok(ModelRelationEvaluation::Undefined(
            crate::temporal::UndefinedCause::Kernel(undefined),
        )),
        FamilyOutcome::FamilyEvaluated(filament_eval::FamilyResult::Undefined(cause)) => {
            Ok(ModelRelationEvaluation::Undefined(
                crate::temporal::UndefinedCause::Family(cause.undefined_record()),
            ))
        }
        FamilyOutcome::Evaluated(Outcome::Completed(_)) => {
            Ok(ModelRelationEvaluation::Undetermined(
                crate::simulation::model::ClauseOutcome::NotBoolean,
            ))
        }
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            refusal,
        )))) => Ok(ModelRelationEvaluation::Undetermined(
            crate::simulation::model::ClauseOutcome::KernelRefused(refusal),
        )),
        FamilyOutcome::Evaluated(Outcome::Stopped(stop)) => {
            Ok(ModelRelationEvaluation::Undetermined(
                crate::simulation::model::ClauseOutcome::from_kernel_stop(
                    stop,
                    evaluation.location.clone(),
                ),
            ))
        }
        FamilyOutcome::FamilyEvaluated(filament_eval::FamilyResult::Refused(cause)) => {
            Ok(ModelRelationEvaluation::Undetermined(
                crate::simulation::model::ClauseOutcome::family_refusal(
                    cause.as_ref(),
                    evaluation.location.as_ref(),
                ),
            ))
        }
        FamilyOutcome::FamilyEvaluated(filament_eval::FamilyResult::Incomplete(cause)) => {
            Ok(ModelRelationEvaluation::Undetermined(
                crate::simulation::model::ClauseOutcome::FamilyIncomplete(Box::new(
                    crate::semantic_incomplete::snapshot(cause),
                )),
            ))
        }
        #[cfg(seam_probe)]
        FamilyOutcome::__SeamProbe => unreachable!("the seam probe is not a runtime value"),
    }
}

/// FR-167 (ADR-022 GM-3): evaluate the state-graph or probabilistic-claim
/// predicate `predicate` of `package` with its `over` parameter bound to `over` (`None` for a claim
/// with no `over`) at the state whose objects are `current`, through the one
/// clause evaluator (FR-107). The predicate is checked as an invariant body
/// is, so every read observes `current`.
pub fn evaluate_state_predicate(
    package: &CheckedPackage,
    predicate: &(impl filament_checked::model::state_graph::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    over: Option<filament_exact::ObjectReference>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    evaluate_state_predicate_with(package, predicate, current, over, Vec::new(), ctx)
}

/// [`evaluate_state_predicate`] with the slots after `over` bound to
/// `further`, in order: the collection elements a timed guard part reads
/// (FR-230 "Quantified reads").
pub fn evaluate_state_predicate_with(
    package: &CheckedPackage,
    predicate: &(impl filament_checked::model::state_graph::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    over: Option<filament_exact::ObjectReference>,
    further: Vec<Value>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    evaluate_state_predicate_with_reference_bindings(
        package, predicate, current, over, further, None, ctx,
    )
}

/// [`evaluate_state_predicate_with`] with the model subject's FR-1000
/// reference-literal decisions. A fixed literal is constant; a created-object
/// literal is resolved against `current` at this state.
pub(crate) fn evaluate_state_predicate_with_reference_bindings(
    package: &CheckedPackage,
    predicate: &(impl filament_checked::model::state_graph::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    over: Option<filament_exact::ObjectReference>,
    further: Vec<Value>,
    reference_bindings: Option<&crate::simulation::model::ReferenceBindings>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    evaluate_checked_state_predicate(
        package,
        predicate.body(),
        predicate.slots(),
        current,
        Ok(over
            .map(Value::Reference)
            .into_iter()
            .chain(further)
            .collect()),
        reference_bindings,
        ctx,
    )
}

/// The evaluation behind [`evaluate_state_predicate_with_reference_bindings`].
/// It is not generic, so the evaluator it runs is compiled once, here and
/// with this crate's optimisation, instead of in every crate that names a
/// predicate type. An unoptimised copy of the evaluator needs several
/// hundred KiB of stack per call.
fn evaluate_checked_state_predicate(
    package: &CheckedPackage,
    body: Option<CheckedNode<'_>>,
    slots: usize,
    current: &ObjectEnvironment,
    arguments: Result<Vec<Value>, Stop>,
    reference_bindings: Option<&crate::simulation::model::ReferenceBindings>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    let reads = std::collections::BTreeMap::new();
    let machine = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        current,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        ctx,
        package.checked().dispatch_tables(),
    );
    let machine = match reference_bindings {
        Some(bindings) => machine.with_reference_bindings(bindings),
        None => machine,
    };
    let (machine, arguments) = machine.with_entry(arguments);
    machine.run(
        body.ok_or_else(|| InternalFault::new("FR-940", "source-predicate-has-checked-body"))?,
        slots,
        arguments,
    )
}

/// FR-702: evaluate one checked model operation contract against its
/// admitted invocation. `requires` reads the pre-state; `ensures` reads the
/// post-state and may bind the operation result.
#[implements("FR-226-AC-13", "FR-226-AC-16", "FR-940-AC-85")]
pub fn evaluate_operation_contract<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    package: &CheckedPackage,
    clause: &filament_checked::model::operation_clause::CheckedOperationClause,
    observations: &fsl_semantics::model::observation::OperationContractObservations<O>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    evaluate_operation_contract_with_rows(package, clause, observations, None, ctx)
}

fn evaluate_operation_contract_with_rows<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    package: &CheckedPackage,
    clause: &filament_checked::model::operation_clause::CheckedOperationClause,
    observations: &fsl_semantics::model::observation::OperationContractObservations<O>,
    row_field: Option<&RowFieldRead<'_>>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    use filament_semantic_value::location::OperationClauseKind;

    let (bindings, reference_origins) = imported::bind(
        observations,
        clause.parameters().len(),
        clause.has_result(),
        ctx,
    )?;

    let (current, pre) = operation_contract_context(clause.kind(), observations);
    // A requires clause's current observation is already the invocation's
    // pre-state. Its checked reads are marked Pre by the clause checker, but
    // there is no separate `pre(...)` read in that context (checking rejects
    // those). Omitting the read map keeps those ordinary reads on `current`.
    let reads = (clause.kind() == OperationClauseKind::Ensures).then(|| {
        clause
            .reads()
            .map(|(location, observation)| (location.clone(), observation))
            .collect()
    });
    let (machine, bindings) = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        current,
        PreObservation {
            pre_objects: pre,
            reads: reads.as_ref(),
        },
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_row_field(row_field)
    .with_reference_origins(reference_origins)
    .with_entry(bindings);
    machine.run(clause.body().root(), clause.slots(), bindings)
}

/// Borrow the original pre/post authority for either stored or borrowed
/// invocation observations. This never reconstructs or clones fixed O.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn operation_contract_context<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    kind: filament_semantic_value::location::OperationClauseKind,
    observations: &fsl_semantics::model::observation::OperationContractObservations<O>,
) -> (&ObjectEnvironment, Option<&ObjectEnvironment>) {
    use filament_semantic_value::location::OperationClauseKind;
    match kind {
        OperationClauseKind::Requires => (&observations.pre.borrow().environment, None),
        OperationClauseKind::Ensures => (
            &observations.post.borrow().environment,
            Some(&observations.pre.borrow().environment),
        ),
    }
}

/// The same original native runner, requiring its authenticated prepared points.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(crate) fn evaluate_state_clause_frame_with_points_diagnostic<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    package: &CheckedPackage,
    clause: &filament_checked::model::state_clause::CheckedStateClause,
    observations: &fsl_semantics::model::observation::AdmittedObservations<O>,
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    invocation: (
        &mut EvalContext<'_>,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: &diagnostic::PreparedDiagnosticPoints<'_>,
) -> Result<
    fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>,
    fsl_foundation::diagnostic::DiagnosticFrameError,
> {
    points.clear_invocation();
    use fsl_foundation::diagnostic::DiagnosticFrameError;
    if !points.authenticates_source_clause(package.checked(), owner)? {
        return Err(DiagnosticFrameError::Fault(InternalFault::new(
            "diagnostic-points",
            "source-points-belong-to-the-original-entry-graph",
        )));
    }
    points.covers_source_node(package.checked(), clause.body().root(), owner)?;
    points.before_invocation(owner)?;
    let result = evaluate_state_clause_frame_diagnostic_using(
        package,
        clause,
        observations,
        frame,
        invocation,
        owner,
        Some(points),
    )
    .map_err(DiagnosticFrameError::Fault);
    if matches!(
        &result,
        Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Completed { .. })
    ) {
        points.clear_invocation();
    }
    result
}

#[implements("FR-226-AC-13", "FR-226-AC-16", "FR-380-AC-7")]
fn evaluate_state_clause_frame_diagnostic_using<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    package: &CheckedPackage,
    clause: &filament_checked::model::state_clause::CheckedStateClause,
    observations: &fsl_semantics::model::observation::AdmittedObservations<O>,
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    invocation: (
        &mut EvalContext<'_>,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: Option<&diagnostic::PreparedDiagnosticPoints<'_>>,
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, InternalFault> {
    let (ctx, session, identity) = invocation;
    use filament_checked::model::observation::Observation;
    let bounds = match population::authored(clause.population_bounds(), observations)? {
        population::Preflight::Passed(bounds) => bounds,
        population::Preflight::Refused(refusal) => {
            return Ok(population::diagnostic_refusal(refusal))
        }
    };
    let current = match clause.observation() {
        Observation::Current => observations.current.as_ref(),
        Observation::Pre => observations.pre.as_ref(),
        Observation::Post => observations.post.as_ref(),
    }
    .ok_or_else(|| {
        InternalFault::new("S6a", "clause-observations-missing-the-clause-observation")
    })?;
    let pre = observations
        .pre
        .as_ref()
        .map(|original| &original.borrow().environment);
    let slots = clause.slots().max(clause.parameters().len());
    if frame.frame.len() != slots || frame.reference_origins.len() != slots {
        return Err(InternalFault::new(
            "S6a",
            "native-state-frame-has-its-checked-local-slots",
        ));
    }
    let body = clause.body().root();
    let fsl_foundation::diagnostic::ProtocolFrame {
        frame,
        reference_origins,
        unavailable,
        binder_slots: _,
    } = frame;
    if let Err(original) = owner.retain(24) {
        return Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
            cause: original.into(),
            location: None,
            locus: None,
        });
    }
    let work = |units| diagnostic::work(owner, units);
    let storage = |bytes| diagnostic::storage(owner, bytes);
    let machine = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        &current.borrow().environment,
        PreObservation {
            pre_objects: pre,
            reads: Some(clause.read_observations()),
        },
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_checked_population_bounds(Some(bounds))
    .with_session_limits(session)
    .with_diagnostic_accounting(&work, &storage, identity)
    .with_reference_origins(reference_origins);
    let machine = match points {
        Some(points) => machine.with_diagnostic_points(points),
        None => machine,
    };
    machine.run_protocol_frame_diagnostic(body, frame, unavailable)
}

/// The same original native runner, requiring its authenticated prepared points.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(crate) fn evaluate_operation_contract_frame_with_points_diagnostic<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    package: &CheckedPackage,
    clause: &filament_checked::model::operation_clause::CheckedOperationClause,
    observations: &fsl_semantics::model::observation::OperationContractObservations<O>,
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    invocation: (
        &mut EvalContext<'_>,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: &diagnostic::PreparedDiagnosticPoints<'_>,
) -> Result<
    fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>,
    fsl_foundation::diagnostic::DiagnosticFrameError,
> {
    points.clear_invocation();
    use fsl_foundation::diagnostic::DiagnosticFrameError;
    if !points.authenticates_source_clause(package.checked(), owner)? {
        return Err(DiagnosticFrameError::Fault(InternalFault::new(
            "diagnostic-points",
            "source-points-belong-to-the-original-entry-graph",
        )));
    }
    points.covers_source_node(package.checked(), clause.body().root(), owner)?;
    points.before_invocation(owner)?;
    let result = evaluate_operation_contract_frame_diagnostic_using(
        package,
        clause,
        observations,
        frame,
        invocation,
        owner,
        Some(points),
    )
    .map_err(DiagnosticFrameError::Fault);
    if matches!(
        &result,
        Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Completed { .. })
    ) {
        points.clear_invocation();
    }
    result
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn evaluate_operation_contract_frame_diagnostic_using<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    package: &CheckedPackage,
    clause: &filament_checked::model::operation_clause::CheckedOperationClause,
    observations: &fsl_semantics::model::observation::OperationContractObservations<O>,
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    invocation: (
        &mut EvalContext<'_>,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: Option<&diagnostic::PreparedDiagnosticPoints<'_>>,
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, InternalFault> {
    let (ctx, session, identity) = invocation;
    use filament_semantic_value::location::OperationClauseKind;
    let body = clause.body().root();
    let slots = clause.slots().max(clause.parameters().len());
    if frame.frame.len() != slots || frame.reference_origins.len() != slots {
        return Err(InternalFault::new(
            "FR-702",
            "native-operation-frame-retains-checked-slots-and-observation-table",
        ));
    }
    let (current, pre) = operation_contract_context(clause.kind(), observations);
    let reads = (clause.kind() == OperationClauseKind::Ensures).then(|| clause.read_observations());
    let fsl_foundation::diagnostic::ProtocolFrame {
        frame,
        reference_origins,
        unavailable,
        binder_slots: _,
    } = frame;
    if let Err(original) = owner.retain(24) {
        return Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
            cause: original.into(),
            location: None,
            locus: None,
        });
    }
    let work = |units| diagnostic::work(owner, units);
    let storage = |bytes| diagnostic::storage(owner, bytes);
    let machine = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        current,
        PreObservation {
            pre_objects: pre,
            reads,
        },
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_session_limits(session)
    .with_diagnostic_accounting(&work, &storage, identity)
    .with_reference_origins(reference_origins);
    let machine = match points {
        Some(points) => machine.with_diagnostic_points(points),
        None => machine,
    };
    machine.run_protocol_frame_diagnostic(body, frame, unavailable)
}

/// [`evaluate_state_predicate`] for an `on each` activation's `when` guard,
/// which binds the `over` parameter at slot 0 and the trigger binder at slot
/// 1, both to the one object `bound` the activation names (FR-337 "`on each`
/// activation at S3").
pub fn evaluate_activation_guard(
    package: &CheckedPackage,
    guard: &(impl filament_checked::model::state_graph::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    bound: filament_exact::ObjectReference,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    evaluate_activation_guard_with_reference_bindings(package, guard, current, bound, None, ctx)
}

/// [`evaluate_activation_guard`] with the model subject's FR-1000 literal
/// decisions. Temporal guards share the clause's admitted reference bindings
/// with its formula atoms and capture initializers.
#[implements("FR-1000-AC-5")]
pub(crate) fn evaluate_activation_guard_with_reference_bindings(
    package: &CheckedPackage,
    guard: &(impl filament_checked::model::state_graph::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    bound: filament_exact::ObjectReference,
    reference_bindings: Option<&crate::simulation::model::ReferenceBindings>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    let reads = std::collections::BTreeMap::new();
    let machine = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        current,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        ctx,
        package.checked().dispatch_tables(),
    );
    let machine = match reference_bindings {
        Some(bindings) => machine.with_reference_bindings(bindings),
        None => machine,
    };
    machine.run(
        guard
            .body()
            .ok_or_else(|| InternalFault::new("FR-940", "source-guard-has-checked-body"))?,
        guard.slots(),
        vec![Value::Reference(bound.clone()), Value::Reference(bound)],
    )
}

/// The binders a `holds` condition of a temporal clause reads (FR-337,
/// FR-860): the object the clause's `over` parameter is bound to and the
/// captures the activation it is read for fixed, in source order.
#[derive(Clone, Copy, Debug)]
pub struct HoldsBinders<'a> {
    /// The `over` object.
    pub over: &'a filament_exact::ObjectReference,
    /// The activation's capture values; empty for a clause with none.
    pub captures: &'a [Value],
}

/// A `holds` atom of a temporal clause as both routes name it (FR-940
/// "Package forms of the source-checked evaluators"): the clause node's key
/// and the atom's use position in the clause formula walked in pre-order,
/// one position per use of a node. The package's `formula_graph()` lists the
/// same pre-order (FR-515 "One evaluator formula"), so the position names
/// one atom on the source route's `CheckedFormula` and on the package's
/// view alike.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HoldsAtom {
    /// The clause's `temporal`/`temporal_clause` node.
    pub clause: NodeKey,
    /// The atom's use position in the formula's pre-order.
    pub position: usize,
}

/// An exact consuming-use projection or its unchanged evaluator call failed.
#[derive(Debug, thiserror::Error)]
pub enum TemporalUseFailure {
    /// The evaluator's existing admission or execution failure.
    #[error(transparent)]
    Call(#[from] CallFailure),
    /// The original consuming-use or native-accounting refusal.
    #[error(transparent)]
    Use(#[from] fsl_package_read::occurrence_source::UseSourceRefusal),
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub(crate) fn evaluate_holds_at_claim(
    package: &CheckedPackage,
    atom: &HoldsAtom,
    over: Value,
    captures: &[Value],
    objects: &ObjectEnvironment,
    ctx: &mut EvalContext<'_>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<Evaluation, CallFailure> {
    let (clause, condition, slots) = source_condition_for_use(package.checked(), atom, claim)?;
    let bindings = holds_bindings(clause, over, captures, ctx);
    let (machine, bindings) = Machine::new(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        objects,
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_entry(bindings);
    machine
        .run(condition, slots, bindings)
        .map_err(CallFailure::Fault)
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub(crate) fn evaluate_model_holds_at_claim(
    package: &CheckedPackage,
    atom: &HoldsAtom,
    over: Value,
    absent_population: Option<&PopulationKey>,
    captures: &[Value],
    objects: &ObjectEnvironment,
    reference_bindings: &crate::simulation::model::ReferenceBindings,
    ctx: &mut EvalContext<'_>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<Evaluation, CallFailure> {
    evaluate_model_holds_at_claim_with_rows(
        package,
        atom,
        over,
        absent_population,
        captures,
        objects,
        reference_bindings,
        ctx,
        claim,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-1097-AC-10")]
pub(crate) fn evaluate_model_holds_at_claim_with_rows(
    package: &CheckedPackage,
    atom: &HoldsAtom,
    over: Value,
    absent_population: Option<&PopulationKey>,
    captures: &[Value],
    objects: &ObjectEnvironment,
    reference_bindings: &crate::simulation::model::ReferenceBindings,
    ctx: &mut EvalContext<'_>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    row_field: Option<&RowFieldRead<'_>>,
) -> Result<Evaluation, CallFailure> {
    let (clause, condition, slots) = source_condition_for_use(package.checked(), atom, claim)?;
    let reads = std::collections::BTreeMap::new();
    let absent = match absent_population {
        Some(population) => {
            let Value::Reference(key) = &over else {
                return Err(CallFailure::Fault(InternalFault::new(
                    "FR-125",
                    "absent-model-over-is-reference",
                )));
            };
            Some((population, key.clone()))
        }
        None => None,
    };
    let bindings = holds_bindings(clause, over, captures, ctx);
    let mut machine = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        objects,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_reference_bindings(reference_bindings)
    .with_row_field(row_field);
    if let Some((population, key)) = absent {
        machine = machine.with_absent_key(0, population.as_str().to_owned(), key.clone());
        if clause.clause().trigger().is_some() {
            machine = machine.with_absent_key(1, population.as_str().to_owned(), key);
        }
    }
    let (machine, bindings) = machine.with_entry(bindings);
    machine
        .run(condition, slots, bindings)
        .map_err(CallFailure::Fault)
}

/// Evaluate a source condition at its actual authored claim without a package join.
#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn evaluate_holds_traced_at_claim(
    package: &CheckedPackage,
    atom: &HoldsAtom,
    binders: HoldsBinders<'_>,
    objects: &ObjectEnvironment,
    observation: ObservationIdentity,
    ctx: &mut EvalContext<'_>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<ClauseEvaluation, CallFailure> {
    let HoldsBinders { over, captures } = binders;
    let (clause, condition, slots) = source_condition_for_use(package.checked(), atom, claim)?;
    // `over` is slot 0 and the condition's receiver: a value read from
    // it is rooted at its declared object identity (FR-107 "The
    // receiver path").
    let subject = s6a::separation::ValuePathSubject::Object(over.clone());
    let mut trail = s6a::separation::Trail::new(observation.clone(), None);
    trail.receiver = Some(over.clone());
    trail.bindings.push(Some(subject.clone()));
    let bindings = holds_bindings(clause, Value::Reference(over.clone()), captures, ctx);
    let (machine, bindings) = Machine::new(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        objects,
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_trail(trail)
    .with_entry(bindings);
    let (evaluation, trail) = machine
        .run_traced(condition, slots, bindings)
        .map_err(CallFailure::Fault)?;
    Ok(ClauseEvaluation::new(
        evaluation,
        trail,
        Some(RuntimeValuePath {
            observation,
            subject,
            steps: Vec::new(),
        }),
    ))
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub(crate) fn evaluate_guard_at_claim(
    package: &CheckedPackage,
    clause: &NodeKey,
    over: Value,
    objects: &ObjectEnvironment,
    ctx: &mut EvalContext<'_>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<Evaluation, CallFailure> {
    let (guard, slots) = source_clause_for_use(package.checked(), clause, claim)?
        .guard()
        .ok_or_else(|| CallFailure::Fault(InternalFault::new("S6a", "guard-resolved-by-clause")))?;
    let bindings = guard_bindings(over, ctx);
    let (machine, bindings) = Machine::new(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        objects,
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_entry(bindings);
    machine
        .run(guard.root(), slots, bindings)
        .map_err(CallFailure::Fault)
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub(crate) fn evaluate_model_guard_at_claim(
    package: &CheckedPackage,
    clause: &NodeKey,
    over: Value,
    absent_population: Option<&PopulationKey>,
    objects: &ObjectEnvironment,
    reference_bindings: &crate::simulation::model::ReferenceBindings,
    ctx: &mut EvalContext<'_>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<Evaluation, CallFailure> {
    evaluate_model_guard_at_claim_with_rows(
        package,
        clause,
        over,
        absent_population,
        objects,
        reference_bindings,
        ctx,
        claim,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-1097-AC-10")]
pub(crate) fn evaluate_model_guard_at_claim_with_rows(
    package: &CheckedPackage,
    clause: &NodeKey,
    over: Value,
    absent_population: Option<&PopulationKey>,
    objects: &ObjectEnvironment,
    reference_bindings: &crate::simulation::model::ReferenceBindings,
    ctx: &mut EvalContext<'_>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    row_field: Option<&RowFieldRead<'_>>,
) -> Result<Evaluation, CallFailure> {
    let (guard, slots) = source_clause_for_use(package.checked(), clause, claim)?
        .guard()
        .ok_or_else(|| CallFailure::Fault(InternalFault::new("S6a", "guard-resolved-by-clause")))?;
    let reads = std::collections::BTreeMap::new();
    let absent = match absent_population {
        Some(population) => {
            let Value::Reference(key) = &over else {
                return Err(CallFailure::Fault(InternalFault::new(
                    "FR-125",
                    "absent-model-over-is-reference",
                )));
            };
            Some((population, key.clone()))
        }
        None => None,
    };
    let bindings = guard_bindings(over, ctx);
    let mut machine = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        objects,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_reference_bindings(reference_bindings)
    .with_row_field(row_field);
    if let Some((population, key)) = absent {
        for slot in [0, 1] {
            machine = machine.with_absent_key(slot, population.as_str().to_owned(), key.clone());
        }
    }
    let (machine, bindings) = machine.with_entry(bindings);
    machine
        .run(guard.root(), slots, bindings)
        .map_err(CallFailure::Fault)
}

/// The most formula uses a pre-order walk of a source formula visits: the
/// view's own bound (FR-515 `FormulaTooLarge`), so the source route names no
/// atom the package's view could not list.
const FORMULA_USES: u64 = fsl_package_read::checked_views::FORMULA_VISITS;

/// The formula nodes of `formula` in pre-order, one entry per use, until
/// `stop` accepts an entry or the walk ends; returns the accepted position
/// and node.
fn formula_uses(
    formula: &filament_checked::model::temporal::CheckedFormula,
    mut stop: impl FnMut(usize, filament_checked::model::temporal::FormulaNodeId) -> bool,
) -> Option<(usize, filament_checked::model::temporal::FormulaNodeId)> {
    let mut pending = vec![formula.root()];
    let mut position = 0_usize;
    while let Some(id) = pending.pop() {
        if u64::try_from(position).map_or(true, |visited| visited >= FORMULA_USES) {
            return None;
        }
        if stop(position, id) {
            return Some((position, id));
        }
        let node = formula.nodes().get(id.index())?;
        let operands: Vec<_> = node.operands().collect();
        pending.extend(operands.into_iter().rev());
        position += 1;
    }
    None
}

impl HoldsAtom {
    /// The atom `atom` of the source clause `clause`: its first use in the
    /// formula's pre-order. `None` for a node the formula does not use.
    pub fn of_source(
        clause: &filament_checked::model::temporal::CheckedTemporalClauseNode,
        atom: filament_checked::model::temporal::FormulaNodeId,
    ) -> Option<Self> {
        let evaluator_clause = clause.clause();
        formula_uses(evaluator_clause.formula(), |_, id| id == atom).map(|(position, _)| Self {
            clause: clause.identity().clone(),
            position,
        })
    }

    /// The source formula node this atom's position names in `clause`.
    fn source_node(
        &self,
        clause: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    ) -> Option<filament_checked::model::temporal::FormulaNodeId> {
        let evaluator_clause = clause.clause();
        formula_uses(evaluator_clause.formula(), |position, _| {
            position == self.position
        })
        .map(|(_, id)| id)
    }
}

/// The source clause node whose key is `clause`. Two declarations of one
/// clause node share its conditions and guard (FR-337), so the first is the
/// one every evaluator reads.
fn source_clause<'g>(
    graph: &'g filament_checked::CheckedGraph,
    clause: &NodeKey,
) -> Result<&'g filament_checked::model::temporal::CheckedTemporalClauseNode, CallFailure> {
    graph
        .temporal_clauses()
        .iter()
        .find(|found| *found.identity() == *clause)
        .ok_or_else(|| {
            CallFailure::Fault(InternalFault::new(
                "S6a",
                "temporal-clause-resolved-by-package",
            ))
        })
}

#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
fn source_clause_for_use<'g>(
    graph: &'g filament_checked::CheckedGraph,
    clause: &NodeKey,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<&'g filament_checked::model::temporal::CheckedTemporalClauseNode, CallFailure> {
    graph
        .temporal_clauses()
        .iter()
        .find(|node| {
            *node.identity() == *clause && claim.node() == clause && node.claim() == claim.origin()
        })
        .ok_or_else(|| {
            CallFailure::Fault(InternalFault::new(
                "FR-940",
                "actual-temporal-claim-resolved",
            ))
        })
}

#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
fn source_condition_for_use<'g>(
    graph: &'g filament_checked::CheckedGraph,
    atom: &HoldsAtom,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<
    (
        &'g filament_checked::model::temporal::CheckedTemporalClauseNode,
        CheckedNode<'g>,
        usize,
    ),
    CallFailure,
> {
    let clause = source_clause_for_use(graph, &atom.clause, claim)?;
    let (condition, slots) = atom
        .source_node(clause)
        .and_then(|node| {
            clause
                .conditions()
                .get(&node.index())
                .map(|(body, slots)| (body.root(), *slots))
        })
        .ok_or_else(|| {
            CallFailure::Fault(InternalFault::new("S6a", "holds-atom-resolved-by-clause"))
        })?;
    Ok((clause, condition, slots))
}

/// The source clause, checked condition and slot count of `atom`. A
/// position that is no `holds` use of the clause is a fault.
fn source_condition<'g>(
    graph: &'g filament_checked::CheckedGraph,
    atom: &HoldsAtom,
) -> Result<
    (
        &'g filament_checked::model::temporal::CheckedTemporalClauseNode,
        CheckedNode<'g>,
        usize,
    ),
    CallFailure,
> {
    let clause = source_clause(graph, &atom.clause)?;
    let (condition, slots) = atom
        .source_node(clause)
        .and_then(|node| {
            clause
                .conditions()
                .get(&node.index())
                .map(|(body, slots)| (body.root(), *slots))
        })
        .ok_or_else(|| {
            CallFailure::Fault(
                InternalFault::new("S6a", "holds-atom-resolved-by-clause")
                    .with_named(vec![("position", atom.position.to_string())]),
            )
        })?;
    Ok((clause, condition, slots))
}

/// The slot bindings of a `holds` condition of `clause` (FR-337 "Captures at
/// S3"): `over` at slot 0, the hidden trigger slot of an `on each` clause
/// bound to `over` as well (no condition reads it), then the activation's
/// `captures` in source order (FR-860).
///
/// # Errors
///
/// The kernel stop of a bounded copy of `over` or a capture.
fn holds_bindings(
    clause: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    over: Value,
    captures: &[Value],
    ctx: &EvalContext<'_>,
) -> Result<Vec<Value>, Stop> {
    let bounds = ctx.bounds();
    let trigger = match clause.clause().trigger() {
        Some(_) => Some(over.checked_copy(bounds)?),
        None => None,
    };
    let mut bindings = vec![over];
    bindings.extend(trigger);
    for capture in captures {
        bindings.push(capture.checked_copy(bounds)?);
    }
    Ok(bindings)
}

/// The slot bindings of a guard of `clause`: `over` at slot 0 and at the
/// hidden trigger slot 1.
///
/// # Errors
///
/// The kernel stop of the bounded copy of `over`.
fn guard_bindings(over: Value, ctx: &EvalContext<'_>) -> Result<Vec<Value>, Stop> {
    let copy = over.checked_copy(ctx.bounds())?;
    Ok(vec![over, copy])
}

/// FR-337 "Capture observation": evaluate a capture's initializer `capture`
/// over `current`, the observation at the activation position, with the
/// binders in scope bound to `bindings` in slot order: the `over` parameter,
/// the trigger binder of an `on each` activation and the values of the
/// earlier captures. `absent` names the slots bound to the `absent-key`
/// parameter and the population it names, where the instance's key holds no
/// object conforming to the `over` parameter's type (see
/// [`evaluate_activation_guard_at_absent_key`]).
pub fn evaluate_capture(
    package: &CheckedPackage,
    capture: &(impl filament_checked::model::state_graph::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    bindings: Vec<Value>,
    absent: Option<(Vec<usize>, String)>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    evaluate_capture_with_reference_bindings(package, capture, current, bindings, absent, None, ctx)
}

/// [`evaluate_capture`] with the model subject's FR-1000 literal decisions.
#[implements("FR-1000-AC-5")]
pub(crate) fn evaluate_capture_with_reference_bindings(
    package: &CheckedPackage,
    capture: &(impl filament_checked::model::state_graph::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    bindings: Vec<Value>,
    absent: Option<(Vec<usize>, String)>,
    reference_bindings: Option<&crate::simulation::model::ReferenceBindings>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    evaluate_capture_with_rows(
        package,
        capture,
        current,
        bindings,
        absent,
        reference_bindings,
        ctx,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-1097-AC-10")]
pub(crate) fn evaluate_capture_with_rows(
    package: &CheckedPackage,
    capture: &(impl filament_checked::model::state_graph::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    bindings: Vec<Value>,
    absent: Option<(Vec<usize>, String)>,
    reference_bindings: Option<&crate::simulation::model::ReferenceBindings>,
    ctx: &mut EvalContext<'_>,
    row_field: Option<&RowFieldRead<'_>>,
) -> Result<Evaluation, InternalFault> {
    let reads = std::collections::BTreeMap::new();
    let machine = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        current,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_row_field(row_field);
    let machine = match reference_bindings {
        Some(bindings) => machine.with_reference_bindings(bindings),
        None => machine,
    };
    let machine = match absent {
        Some((slots, binding)) => machine.with_absent_parameters(slots, binding),
        None => machine,
    };
    machine.run(
        capture
            .body()
            .ok_or_else(|| InternalFault::new("FR-940", "source-capture-has-checked-body"))?,
        capture.slots(),
        bindings,
    )
}

/// [`evaluate_activation_guard`] for an instance whose key holds no object
/// conforming to the `over` parameter's type: both binders are the
/// `absent-key` parameter, `key` the reference to read them as where one is a
/// `lookup`'s operand (see [`evaluate_state_predicate_at_absent_key`]).
pub fn evaluate_activation_guard_at_absent_key(
    package: &CheckedPackage,
    guard: &(impl filament_checked::model::state_graph::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    key: filament_exact::ObjectReference,
    binding: String,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    evaluate_activation_guard_at_absent_key_with_reference_bindings(
        package, guard, current, key, binding, None, ctx,
    )
}

/// [`evaluate_activation_guard_at_absent_key`] with the model subject's
/// FR-1000 literal decisions.
pub(crate) fn evaluate_activation_guard_at_absent_key_with_reference_bindings(
    package: &CheckedPackage,
    guard: &(impl filament_checked::model::state_graph::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    key: filament_exact::ObjectReference,
    binding: String,
    reference_bindings: Option<&crate::simulation::model::ReferenceBindings>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    let reads = std::collections::BTreeMap::new();
    let machine = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        current,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        ctx,
        package.checked().dispatch_tables(),
    );
    let machine = match reference_bindings {
        Some(bindings) => machine.with_reference_bindings(bindings),
        None => machine,
    };
    machine.with_absent_parameters(vec![0, 1], binding).run(
        guard
            .body()
            .ok_or_else(|| InternalFault::new("FR-940", "source-guard-has-checked-body"))?,
        guard.slots(),
        vec![Value::Reference(key.clone()), Value::Reference(key)],
    )
}

/// [`evaluate_state_predicate`] for an instance of the claim's `over`
/// parameter whose key holds in the state no object conforming to the
/// parameter's type (FR-125 Instancing). `key` is the reference to read the
/// parameter as where it is a `lookup`'s operand, the guard: the reference
/// of the parameter's type under the instance's key. Every other read through
/// the parameter is `absent-key` undefined; an expression that does not read
/// it evaluates normally. `binding` names the instance's population in the
/// undefined value.
pub fn evaluate_state_predicate_at_absent_key(
    package: &CheckedPackage,
    predicate: &(impl filament_checked::model::state_graph::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    key: filament_exact::ObjectReference,
    binding: String,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    evaluate_state_predicate_at_absent_key_with_reference_bindings(
        package, predicate, current, key, binding, None, ctx,
    )
}

/// [`evaluate_state_predicate_at_absent_key`] with the subject's FR-1000
/// reference-literal decisions.
pub(crate) fn evaluate_state_predicate_at_absent_key_with_reference_bindings(
    package: &CheckedPackage,
    predicate: &(impl filament_checked::model::state_graph::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    key: filament_exact::ObjectReference,
    binding: String,
    reference_bindings: Option<&crate::simulation::model::ReferenceBindings>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    let reads = std::collections::BTreeMap::new();
    let machine = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        current,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        ctx,
        package.checked().dispatch_tables(),
    );
    let machine = match reference_bindings {
        Some(bindings) => machine.with_reference_bindings(bindings),
        None => machine,
    };
    machine.with_absent_parameter(0, binding).run(
        predicate
            .body()
            .ok_or_else(|| InternalFault::new("FR-940", "source-predicate-has-checked-body"))?,
        predicate.slots(),
        vec![Value::Reference(key)],
    )
}

/// ADR-027 ST-1 to ST-9, PD-1: evaluate one checked protocol slot `body` (a
/// node's constraint or the protocol's `terminal when` predicate) of
/// `package` through the one clause evaluator (FR-107), at the state whose
/// objects are `current`. `frame[i]` is the value of the protocol's binder
/// `i` (`CheckedSlots::binders`), `None` for one that is not bound; the
/// frame is extended to the slots the body's own lets and queries bind.
/// Like an invariant's, a slot body reads no `pre(..)`, so every model read
/// observes `current`.
pub fn evaluate_protocol_slot(
    package: &CheckedPackage,
    body: &filament_checked::CheckedBody,
    mut frame: Vec<Option<Value>>,
    current: &ObjectEnvironment,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    frame.resize_with(body.frame_slots(frame.len()), || None);
    let reads = std::collections::BTreeMap::new();
    Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        current,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        ctx,
        package.checked().dispatch_tables(),
    )
    .run_frame(body.root(), frame)
}

/// Evaluate the checked protocol frame before any result adapter drops its
/// value origins, original stop or occurrence.
/// The caller supplies the actual context and explicit evaluation-session policy.
#[implements("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
#[cfg(test)]
pub(crate) fn evaluate_protocol_slot_native_frame(
    package: &CheckedPackage,
    body: &filament_checked::CheckedBody,
    frame: fsl_foundation::diagnostic::ProtocolFrame<evaluate::ReferenceOrigins>,
    current: &ObjectEnvironment,
    ctx: &mut EvalContext<'_>,
    session: SessionLimits,
) -> Result<Result<evaluate::DiagnosticRun, evaluate::UnavailableRead>, InternalFault> {
    let fsl_foundation::diagnostic::ProtocolFrame {
        mut frame,
        reference_origins,
        unavailable,
        binder_slots: _,
    } = frame;
    frame.resize_with(body.frame_slots(frame.len()), || None);
    let reads = std::collections::BTreeMap::new();
    Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        current,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_session_limits(session)
    .with_reference_origins(reference_origins)
    .run_protocol_frame_preserving::<true>(body.root(), frame, unavailable)
}

/// Evaluate the same checked protocol body while retaining its native data.
///
/// Caller roots carry their original explicit reference origins. Unavailable
/// roots remain lazy reads; no value, population or missing-frame guard is
/// inferred. The request owner supplies work; the caller funds later retention.
#[implements("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
pub(crate) fn evaluate_protocol_slot_diagnostic(
    package: &CheckedPackage,
    body: &filament_checked::CheckedBody,
    frame: fsl_foundation::diagnostic::ProtocolFrame<evaluate::ReferenceOrigins>,
    current: &ObjectEnvironment,
    invocation: (
        &mut EvalContext<'_>,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<
    fsl_foundation::diagnostic::DiagnosticEvaluation<evaluate::ReferenceOrigins>,
    InternalFault,
> {
    evaluate_protocol_slot_diagnostic_using(
        package,
        (body, None),
        frame,
        current,
        invocation,
        owner,
        None,
    )
}

/// The same original native runner, requiring its authenticated prepared points.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(crate) fn evaluate_protocol_slot_with_points_diagnostic(
    package: &CheckedPackage,
    body: &filament_checked::CheckedBody,
    frame: fsl_foundation::diagnostic::ProtocolFrame<evaluate::ReferenceOrigins>,
    current: &ObjectEnvironment,
    invocation: (
        &mut EvalContext<'_>,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: &diagnostic::PreparedDiagnosticPoints<'_>,
) -> Result<
    fsl_foundation::diagnostic::DiagnosticEvaluation<evaluate::ReferenceOrigins>,
    fsl_foundation::diagnostic::DiagnosticFrameError,
> {
    points.clear_invocation();
    use fsl_foundation::diagnostic::DiagnosticFrameError;
    if !points.authenticates_source(package.checked()) {
        return Err(DiagnosticFrameError::Fault(InternalFault::new(
            "diagnostic-points",
            "source-points-belong-to-the-original-entry-graph",
        )));
    }
    points.covers_source_body(package.checked(), body, owner)?;
    points.before_invocation(owner)?;
    let result = evaluate_protocol_slot_diagnostic_using(
        package,
        (body, None),
        frame,
        current,
        invocation,
        owner,
        Some(points),
    )
    .map_err(DiagnosticFrameError::Fault);
    if matches!(
        &result,
        Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Completed { .. })
    ) {
        points.clear_invocation();
    }
    result
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn evaluate_protocol_slot_diagnostic_using(
    package: &CheckedPackage,
    body: (
        &filament_checked::CheckedBody,
        Option<&filament_checked::model::function::FormedUnits>,
    ),
    frame: fsl_foundation::diagnostic::ProtocolFrame<evaluate::ReferenceOrigins>,
    current: &ObjectEnvironment,
    invocation: (
        &mut EvalContext<'_>,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: Option<&diagnostic::PreparedDiagnosticPoints<'_>>,
) -> Result<
    fsl_foundation::diagnostic::DiagnosticEvaluation<evaluate::ReferenceOrigins>,
    InternalFault,
> {
    let (body, formed_units) = body;

    let (ctx, session, identity) = invocation;
    let fsl_foundation::diagnostic::ProtocolFrame {
        mut frame,
        reference_origins,
        unavailable,
        binder_slots: _,
    } = frame;
    let slots = body.frame_slots(frame.len());
    let extra = slots.saturating_sub(frame.len());
    let Some(bytes) = extra
        .checked_mul(std::mem::size_of::<Option<Value>>())
        .and_then(|bytes| u64::try_from(bytes).ok())
    else {
        return Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
            cause: fsl_foundation::budget::DiagnosticStop::SizeOverflow,
            location: None,
            locus: None,
        });
    };
    let Some(bytes) = bytes.checked_add(24) else {
        return Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
            cause: fsl_foundation::budget::DiagnosticStop::SizeOverflow,
            location: None,
            locus: None,
        });
    };
    if let Err(original) = owner.retain(bytes) {
        return Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
            cause: original.into(),
            location: None,
            locus: None,
        });
    }
    if frame.try_reserve_exact(extra).is_err() {
        let Some(requested) = slots.checked_mul(std::mem::size_of::<Option<Value>>()) else {
            return Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
                cause: fsl_foundation::budget::DiagnosticStop::SizeOverflow,
                location: None,
                locus: None,
            });
        };
        return Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
            cause: fsl_foundation::budget::DiagnosticStop::Allocation { requested },
            location: None,
            locus: None,
        });
    }
    frame.resize_with(slots, || None);
    let work = |units| diagnostic::work(owner, units);
    let storage = |bytes| diagnostic::storage(owner, bytes);
    let reads = std::collections::BTreeMap::new();
    let machine = Machine::with_pre(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        current,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_session_limits(session)
    .with_diagnostic_accounting(&work, &storage, identity)
    .with_reference_origins(reference_origins);
    let machine = match points {
        Some(points) => machine.with_diagnostic_points(points),
        None => machine,
    };
    let mut machine = match formed_units {
        Some(formed) => machine.with_formed_units(formed),
        None => machine,
    };
    match machine.take_entry_stop() {
        None => machine.run_protocol_frame_diagnostic(body.root(), frame, unavailable),
        // Seeding is preparation before the native body starts. Its original
        // stop has no detected VM point; no later lookup or location clone may
        // replace it.
        Some(stop) => Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
            cause: fsl_foundation::budget::DiagnosticStop::from(stop),
            location: None,
            locus: None,
        }),
    }
}

/// FSpec FR-800: evaluate one checked `satisfies` or objective body of a
/// plan synthesis over `package`. `scope` is the unit's scope with the plan
/// value's records and operation enum declared
/// (the checker's `CheckedPlan::scope`, as its evaluator view), which the
/// body's record reads resolve against; `frame[0]` is the plan value. A plan value reads
/// no object, so the body observes no object environment.
pub fn evaluate_plan_body(
    package: &CheckedPackage,
    scope: &filament_checked::model::scope::CheckedScopeView,
    body: &filament_checked::CheckedBody,
    frame: Vec<Option<Value>>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    evaluate_plan_node(package, scope, body.root(), frame, ctx)
}

/// Evaluate a checked subexpression of a plan body with the same scope,
/// local frame and context as [`evaluate_plan_body`]. This lets a per-step
/// objective evaluate its sum separately from its constant offset.
/// Unlike `evaluate_bare_expression`, the node already belongs to the
/// checked source graph and needs its synthetic plan scope; it does not
/// construct a bytes-only expression projection or a second evaluator.
#[implements("FR-755-AC-2")]
pub fn evaluate_plan_node(
    package: &CheckedPackage,
    scope: &filament_checked::model::scope::CheckedScopeView,
    node: filament_checked::CheckedNode<'_>,
    mut frame: Vec<Option<Value>>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    frame.resize_with(node.body().frame_slots(frame.len()), || None);
    let objects = ObjectEnvironment::default();
    let reads = std::collections::BTreeMap::new();
    Machine::with_pre(
        scope,
        package.checked(),
        Some(package.clock_declaration_table()),
        &objects,
        PreObservation {
            pre_objects: None,
            reads: Some(&reads),
        },
        ctx,
        package.checked().dispatch_tables(),
    )
    .for_plan_objective()
    .run_frame(node, frame)
}

/// Evaluate the declared function `function` of `package` on `arguments`,
/// one value per parameter in declared order, over no model state: the
/// function a `join predicate(..)` names is pure and reads only its
/// arguments (FR-206-AC-11). A `function` the package does not declare is an
/// internal fault, as the join was checked against the package.
pub(crate) fn evaluate_join_predicate(
    package: &CheckedPackage,
    function: &NodeKey,
    arguments: Vec<Value>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    let state = package
        .checked()
        .functions()
        .function_by_identity(function)
        .ok_or_else(|| InternalFault::new("S6a", "join-predicate-function-resolves"))?;
    let objects = ObjectEnvironment::default();
    Machine::new(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        &objects,
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_formed_units(state.formed_units())
    .run(state.body(), state.slots(), arguments)
}

/// The original pure join function with mandatory prepared native points.
/// Arguments are already-produced Booleans and move into the actual frame;
/// lookup failure, foreign authority and native stops remain distinct.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(crate) fn evaluate_join_predicate_with_points_diagnostic(
    package: &CheckedPackage,
    function: &NodeKey,
    arguments: Vec<Value>,
    invocation: (
        &mut EvalContext<'_>,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: &diagnostic::PreparedDiagnosticPoints<'_>,
) -> Result<
    fsl_foundation::diagnostic::DiagnosticEvaluation<evaluate::ReferenceOrigins>,
    fsl_foundation::diagnostic::DiagnosticFrameError,
> {
    use fsl_foundation::diagnostic::{DiagnosticEvaluation, DiagnosticFrameError};
    let (ctx, session, identity) = invocation;
    points.clear_invocation();
    if !points.authenticates_source(package.checked()) {
        return Err(DiagnosticFrameError::Fault(InternalFault::new(
            "diagnostic-points",
            "join-points-belong-to-the-original-entry-graph",
        )));
    }
    let body = package
        .checked()
        .diagnostic_join_function_with_work(
            function,
            &mut |_| {
                ctx.bounds().poll().map_err(|stop| {
                    DiagnosticFrameError::Budget(fsl_foundation::budget::BudgetStop::from(stop))
                })
            },
            &mut |left, right| bare::admit_native_frame_key_comparison(left, right, owner),
        )?
        .ok_or_else(|| {
            DiagnosticFrameError::Fault(InternalFault::new(
                "S6a",
                "join-predicate-function-resolves",
            ))
        })?;
    points.covers_source_node(package.checked(), body, owner)?;
    points.before_invocation(owner)?;
    let state = package
        .checked()
        .functions()
        .function_by_identity(function)
        .ok_or_else(|| {
            DiagnosticFrameError::Fault(InternalFault::new(
                "S6a",
                "join-predicate-function-resolves",
            ))
        })?;
    let frame = prepare_join_frame(arguments, state.slots(), owner)?;
    let objects = ObjectEnvironment::default();
    let result = evaluate_protocol_slot_diagnostic_using(
        package,
        (body.body(), Some(state.formed_units())),
        frame,
        &objects,
        (ctx, session, identity),
        owner,
        Some(points),
    )
    .map_err(DiagnosticFrameError::Fault);
    if matches!(&result, Ok(DiagnosticEvaluation::Completed { .. })) {
        points.clear_invocation();
    }
    result
}

/// Move already produced Boolean join arguments into the original funded frame.
#[implements("FR-226-AC-13")]
fn prepare_join_frame(
    arguments: Vec<Value>,
    slots: usize,
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<
    fsl_foundation::diagnostic::ProtocolFrame<evaluate::ReferenceOrigins>,
    fsl_foundation::diagnostic::DiagnosticFrameError,
> {
    use fsl_foundation::diagnostic::{DiagnosticFrameError, ProtocolFrame};
    let count = slots.max(arguments.len());
    let bytes = count
        .checked_mul(
            std::mem::size_of::<Option<Value>>()
                + std::mem::size_of::<evaluate::ReferenceOrigins>(),
        )
        .and_then(|n| n.checked_add(2 * std::mem::size_of::<Vec<()>>()))
        .ok_or(DiagnosticFrameError::SizeOverflow)?;
    owner
        .retain(u64::try_from(bytes).map_err(|_| DiagnosticFrameError::SizeOverflow)?)
        .map_err(DiagnosticFrameError::Budget)?;
    let mut frame = Vec::new();
    let mut origins = Vec::new();
    frame
        .try_reserve_exact(count)
        .map_err(|_| DiagnosticFrameError::Allocation {
            requested: count * std::mem::size_of::<Option<Value>>(),
        })?;
    origins
        .try_reserve_exact(count)
        .map_err(|_| DiagnosticFrameError::Allocation {
            requested: count * std::mem::size_of::<evaluate::ReferenceOrigins>(),
        })?;
    frame.extend(arguments.into_iter().map(Some));
    frame.resize_with(count, || None);
    origins.resize_with(count, evaluate::ReferenceOrigins::default);
    let frame = ProtocolFrame {
        frame,
        reference_origins: origins,
        unavailable: std::collections::BTreeMap::new(),
        binder_slots: std::collections::BTreeMap::new(),
    };
    Ok(frame)
}

/// The F-layer diagnostic code of an [`InputRefusal`], as the catalog enum.
/// The refusal lives in the `no_std` leaf `filament-semantic-value`, which
/// names the same code as a string ([`InputRefusal::code`]) but cannot name
/// `fsl-foundation`'s enum, so the enum mapping is made here, beside
/// [`CheckedPackage::call`]'s and [`CheckedPackage::evaluate`]'s admission
/// code.
pub fn input_refusal_code(refusal: &InputRefusal) -> fsl_foundation::diagnostic::Code {
    use fsl_foundation::diagnostic::Code;
    match refusal {
        InputRefusal::UnknownFunction(_) | InputRefusal::UnknownClause(_) => {
            Code::MissingDeclaration
        }
        InputRefusal::Arity { .. } | InputRefusal::WrongValueKind { .. } => {
            Code::InvalidRuntimeInput
        }
        InputRefusal::DanglingReference { .. } => Code::DanglingReference,
        InputRefusal::ObservationsMismatch | InputRefusal::DuplicateClause(_) => {
            Code::InvalidRuntimeInput
        }
    }
}

/// The catalog code of a supplied-phase stop (FR-277), by the cause it
/// already has elsewhere in FSL: an input refusal its own, a cancellation
/// `cancelled`, and a ceiling, a denied reservation or an unrepresentable
/// size `resource_exhausted`.
pub fn supplied_stop_code(stop: &SuppliedStop) -> fsl_foundation::diagnostic::Code {
    use fsl_foundation::diagnostic::Code;
    match &stop.cause {
        SuppliedCause::Input { refusal, .. } => input_refusal_code(refusal),
        SuppliedCause::Cancelled(_) => Code::Cancelled,
        SuppliedCause::Limit(_) | SuppliedCause::Storage(_) | SuppliedCause::Capacity(_) => {
            Code::ResourceExhausted
        }
    }
}

/// The catalog cause under [`supplied_stop_code`], where the cause names
/// one.
pub fn supplied_stop_cause(stop: &SuppliedStop) -> Option<&'static str> {
    use fsl_foundation::diagnostic::{ALLOCATION_FAILED, RESERVATION_SIZE_OVERFLOW};
    match &stop.cause {
        SuppliedCause::Input { refusal, .. } => Some(refusal.cause()),
        SuppliedCause::Storage(_) => Some(ALLOCATION_FAILED.cause()),
        SuppliedCause::Capacity(_) => Some(RESERVATION_SIZE_OVERFLOW.cause()),
        SuppliedCause::Limit(_) | SuppliedCause::Cancelled(_) => None,
    }
}

/// FR-090 "contract boundary": the FSpec catalog code and cause a family
/// `Undefined` reason is reported under, derived from the reason and never
/// stored. `incomplete-closure` is FSpec FR-153-AC-14's
/// `incomplete_population`/`unclosed-subtypes` (FR-084-AC-2: one result
/// under two names); every other family reason is a genuine undefined result
/// with no catalog code. The reason lives in the `no_std` leaf
/// `filament-semantic-value`, so the mapping is made here, as
/// [`input_refusal_code`]'s is.
pub fn undefined_contract_code(
    reason: filament_semantic_value::catalog::UndefinedReason,
) -> Option<CatalogCode> {
    use filament_semantic_value::catalog::UndefinedReason;
    match reason {
        UndefinedReason::IncompleteClosure => Some(CatalogCode::new(
            "incomplete_population",
            "unclosed-subtypes",
        )),
        UndefinedReason::PreconditionFalse
        | UndefinedReason::AbsentKey
        | UndefinedReason::OnlyNotOne => None,
    }
}

/// FR-115: [`CheckedPackageEvaluation::evaluate_frame`]'s result: the S6a
/// evaluation, unchanged, and the evaluated frame witness when the frame
/// check found a change outside the frame.
#[derive(Debug)]
pub struct FrameEvaluation {
    /// The S6a evaluation: `Completed(true)` when nothing changed outside
    /// the frame, `Completed(false)` when something did, or the family's
    /// refusal when the frame cannot be evaluated over the invocation.
    pub evaluation: Evaluation,
    /// The frame witness: present exactly when the outcome is
    /// `Completed(false)`.
    pub witness: Option<Box<fsl_semantics::model::observation::FrameWitness>>,
}

/// The three-valued result of evaluating one relation tuple.
#[derive(Debug)]
pub enum ModelRelationEvaluation {
    /// The relation body returned true.
    Holds,
    /// The relation body returned false.
    Refuted,
    /// The relation body was undefined.
    Undefined(crate::temporal::UndefinedCause),
    /// Evaluation refused, exhausted its budget, or returned a non-Boolean.
    Undetermined(crate::simulation::model::ClauseOutcome),
}

/// Argument admission for [`CheckedPackage::call`] and
/// [`CheckedPackage::evaluate`]: neither touches `CheckedPackage`'s or
/// `ExpressionRecord`'s private state, so it needs no `check` accessor.
///
/// FR-089-AC-5's declared-maximum pairing is checked here, not only inside
/// the evaluator's own `Machine::resolve_population`
/// (`evaluate.rs`'s `AllInstances`/`Lookup` sites): `ValueType::admits`
/// (`composite.rs`) cannot perform it -- it has no access to the recorded
/// `PopulationId` -> `PopulationBinding` correspondence `objects` carries --
/// so admitting a `Population` argument by presence alone there would let a
/// parameter the checked body never reads (no `allInstances`/`lookup` call
/// on it) through with an unresolved identity or a mismatched declared
/// maximum, silently, whenever nothing consumes it. This function already
/// receives `objects` (used for the analogous `DanglingReference` check
/// below), so the real check belongs here, at admission, mirroring
/// FR-049-AC-2's "wrong-type entries refuse independently" for this crate's
/// own runtime-input admission boundary. Every `Population<T>[N]` argument
/// reaching a checked call is, by construction, a top-level parameter
/// (FR-153's own restriction: it is never nested, so it always reaches this
/// per-parameter loop directly), so this one check covers every reachable
/// case; `Machine::resolve_population`'s own check is kept as defence in
/// depth for a `Value::Population` the type checker's own structural
/// argument-type matching would otherwise have already ruled out at every
/// nested call site.
///
/// FR-049-AC-2: `objects` is admitted whole after the arguments
/// (`slot_admission::admit_objects`): an object of a type the package does not
/// declare, a missing, surplus or ill-typed attribute refuses here, before any
/// dispatch, as `invalid_runtime_input`/`wrong-value-kind`.
pub fn admit_arguments(
    parameters: &[(String, ValueType)],
    arguments: &[Value],
    objects: &ObjectEnvironment,
    types: &TypeEnvironment,
    run: &mut SuppliedRun,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<(), CallFailure> {
    // FR-401-AC-10: a run cancelled before the call is the call's cancellation
    // on every route. An argument's admission observes it and records the stop
    // in the run (FR-277-AC-5); a call with no argument is polled here.
    if parameters.is_empty() {
        run.bounds().poll().map_err(|stop| match stop {
            Stop::Cancelled { cause } => CallFailure::Cancelled(cause),
            stop => CallFailure::Storage { parameter: 0, stop },
        })?;
    }
    admit_argument_values(parameters, arguments, objects, types, run)?;
    // FR-049-AC-2: the object environment is caller input too, admitted
    // whole against the package's own declarations before any dispatch. A
    // cancellation during it names the position after the last argument.
    slot_admission::admit_objects(objects, types, run, parameters.len(), bounds, storage)
}

/// [`admit_arguments`] for an entry whose caller passes no supplied-value run:
/// the run has the default limits and polls the cancel handle of `bounds`, so a
/// handle cancelled before the call stops admission before any dispatch.
fn admit_arguments_under(
    parameters: &[(String, ValueType)],
    arguments: &[Value],
    objects: &ObjectEnvironment,
    types: &TypeEnvironment,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<(), CallFailure> {
    let mut run = SuppliedRun::new(SuppliedLimits::default(), bounds.clone(), storage.clone())
        .map_err(CallFailure::Supplied)?;
    admit_arguments(
        parameters, arguments, objects, types, &mut run, bounds, storage,
    )
}

/// [`admit_arguments`] without the object environment: every argument's
/// arity, membership and reference resolution.
fn admit_argument_values(
    parameters: &[(String, ValueType)],
    arguments: &[Value],
    objects: &ObjectEnvironment,
    types: &TypeEnvironment,
    run: &mut SuppliedRun,
) -> Result<(), CallFailure> {
    if parameters.len() != arguments.len() {
        return Err(InputRefusal::Arity {
            declared: parameters.len(),
            supplied: arguments.len(),
        }
        .into());
    }
    for (parameter, ((_, value_type), argument)) in parameters.iter().zip(arguments).enumerate() {
        // FR-089-AC-6: kernel `ValueType::admits` refuses every
        // `(Population, Population)` pair outright -- the declared-maximum
        // comparison is this FSL-layer check (FR-089-AC-5), not a
        // generic-admission side effect. `Population<T>[N]` is reachable
        // only as a bare parameter type (FR-153's own restriction), so this
        // is the one call site that needs to special-case it: every other
        // parameter type still goes through kernel `admits()` unchanged.
        if let (ValueType::Population(maximum), Value::Population(population_id)) =
            (value_type, argument)
        {
            let resolved = objects
                .resolve_population(population_id.clone())
                .is_some_and(|binding| binding.declared_maximum() == *maximum);
            if !resolved {
                return Err(InputRefusal::WrongValueKind { parameter }.into());
            }
        } else {
            // FR-277: the final membership walk is the admission phase's,
            // one FSV event at a time against the run's cumulative A.
            run.admit(
                SuppliedPhase::Admission,
                parameter,
                types,
                value_type,
                argument,
            )?;
        }
        let mut pending = vec![argument];
        while let Some(value) = pending.pop() {
            run.check_cancelled(SuppliedPhase::Admission, parameter)?;
            match value {
                Value::Reference(reference) => {
                    if !objects.references_are_unresolved()
                        && !objects.objects().contains(reference)
                    {
                        return Err(InputRefusal::DanglingReference { parameter }.into());
                    }
                }
                Value::Option(option) => pending.extend(option.payload()),
                Value::Composite(composite) => {
                    pending.extend(composite.slots().iter().filter_map(|slot| match slot {
                        FieldValue::Present(value) => Some(value),
                        FieldValue::Absent | FieldValue::Null => None,
                    }));
                }
                Value::Collection(collection) => pending.extend(collection.elements()),
                Value::Map(map) => {
                    // A dangling reference refuses the parameter whichever entry
                    // holds it, so the entries are walked in their held order.
                    pending.extend(map.entries().iter().map(|(_, value)| value));
                }
                Value::Union(union) => pending.extend(union.payload()),
                Value::Boolean(_)
                | Value::Integer(_)
                | Value::Rational(_)
                | Value::Decimal(_)
                | Value::Float(_)
                | Value::Quantity(_)
                | Value::String(_)
                | Value::Text(_)
                | Value::Bytes(_)
                | Value::JsonObject(_)
                | Value::Enum(_)
                | Value::ClockReference(_)
                | Value::Population(_)
                | Value::UnavailableSequenceOccurrence
                | Value::Uuid(_)
                | Value::Timestamp(_) => {}
            }
        }
    }
    Ok(())
}

/// The evaluation environment `evaluate_declaration` runs `identity`
/// against: exactly one variant per [`S6aFamilyKind`] family (FR-107),
/// each carrying its own family's real `Env<'a>`. A caller always
/// pairs a `family` with its own matching variant; the mismatched pairs
/// `evaluate_declaration`'s own match handles are a broken invariant, never
/// reachable through [`CheckedPackageEvaluation::call`] or
/// [`CheckedPackageEvaluation::evaluate_clause`].
enum EvaluationTarget<'e, 'a> {
    Value(&'e mut family::EvaluationEnv<'a>),
    ProtocolClause(&'e mut s6a::protocol_clause::ProtocolClauseEnv<'a>),
}

/// The ADR-011 S6a seam for a checked declaration (FR-090, ADR-012 §5.1 S1):
/// one hand-written arm per [`S6aFamilyKind`] variant, each calling that
/// family's `evaluate` hook, and no `_` arm. `S6aFamilyKind` has no
/// `Relation` variant, so no `Relation` declaration reaches S6a
/// (FR-090-AC-4).
///
/// The seam passes the hook's result through unchanged
/// (`EvalOutcome::Kernel(o)` as `FamilyOutcome::Evaluated(o)`,
/// `EvalOutcome::Family(r)` as `FamilyOutcome::FamilyEvaluated(r)`,
/// `Err(fault)` as `Err(fault)`) and builds the [`Evaluation`] from it and
/// the `location` and `losses` the hook recorded in `env` (FR-090-OQ-3
/// ruling). An `identity` the package does not resolve is
/// `Err(InternalFault)` naming stage S6a (FR-090-AC-3).
///
/// `identity` and `env` are `Value`'s `ReferenceEvaluation::Key` and `Env`,
/// because `Value` is the one S6a family. The next family to gain an
/// `S6aFamilyKind` variant brings its own `Key` and `Env`, and reshapes these
/// parameters in that change.
///
/// FR-063 seam: adding an `S6aFamilyKind` variant with no arm here fails
/// `--cfg seam_probe` with `E0004`.
#[deny(clippy::wildcard_enum_match_arm)]
#[deny(clippy::match_wildcard_for_single_variants)]
fn evaluate_declaration(
    family: S6aFamilyKind,
    identity: &NodeKey,
    env: EvaluationTarget<'_, '_>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    let mismatch = || InternalFault::new("S6a", "family-and-evaluation-environment-disagree");
    let (outcome, location, losses, stop, peak_live_occurrences) = match (family, env) {
        (S6aFamilyKind::Value, EvaluationTarget::Value(env)) => {
            let outcome = fsl_semantics::check::ValueFunctionFamily::evaluate(identity, env, ctx)?;
            (
                outcome.into(),
                env.location.take(),
                std::mem::take(&mut env.losses),
                env.stop.take(),
                env.peak_live_occurrences,
            )
        }
        (S6aFamilyKind::ProtocolClause, EvaluationTarget::ProtocolClause(env)) => {
            let outcome = fsl_semantics::check::ProtocolClauseFamily::evaluate(identity, env, ctx)?;
            (
                outcome.into(),
                env.location.take(),
                std::mem::take(&mut env.losses),
                env.stop.take(),
                0,
            )
        }
        (S6aFamilyKind::Value, EvaluationTarget::ProtocolClause(_))
        | (S6aFamilyKind::ProtocolClause, EvaluationTarget::Value(_)) => return Err(mismatch()),
        // FR-063: no arm for `S6aFamilyKind::__SeamProbe` -- under
        // `--cfg seam_probe` this match is deliberately non-exhaustive
        // (`E0004`). Do not add a catch-all to make it compile.
        //
        // The arm below exists only in the probe's build of the crates
        // above `fsl-eval` (`--cfg seam_probe_eval_downstream`):
        // `fsl-replay` depends on this crate, so it must compile there
        // for the root crate's own seams to be reached at all.
        #[cfg(seam_probe_eval_downstream)]
        (S6aFamilyKind::__SeamProbe, _) => {
            unreachable!("never constructed outside the probe build")
        }
    };
    let outcome: FamilyOutcome<Value> = outcome;
    // A family-owned result that took no dispatch of its own still stopped here.
    let stop = match (stop, &outcome) {
        (None, FamilyOutcome::Evaluated(Outcome::Completed(_))) => None,
        (None, _) => Some(Box::new(ctx.stop_record(None, None))),
        (recorded, _) => recorded,
    };
    Ok(Evaluation {
        outcome,
        location,
        losses,
        stop,
        peak_live_occurrences,
    })
}

/// The `{node, occurrence}` the evaluator's `location` stands for: the one
/// `expression` occurrence of an operation node the package locates there. A
/// `value` node (a literal, or a parameter, which the package also records at
/// the body's root) is a leaf, and no evaluation is undefined at a leaf, so
/// leaves are not candidates. `None` when no candidate or more than one
/// remains, so a locus is never a guess (FSpec FR-484: the innermost
/// undefined subexpression).
pub fn expression_locus(
    package: &fsl_package_base::CheckedPackage,
    location: &filament_semantic_value::location::ExpressionLocation,
) -> Option<filament_semantic_value::provenance::OccurrenceKey> {
    let graph = package.checked();
    let mut found = graph
        .occurrences()
        .iter()
        .filter(|(key, at)| {
            *at == location
                && key.origin().role().as_str() == "expression"
                && graph
                    .semantic_graph()
                    .node(key.node())
                    .is_some_and(|node| !node.is_value_node())
        })
        .map(|(key, _)| key.clone());
    let only = found.next()?;
    found.next().is_none().then_some(only)
}

/// `call` and `evaluate` over a
/// [`CheckedPackage`] (ADR-011 §4, ADR-013 T-1, AD-016 Owner decision 6).
/// Once `CheckedPackage` is `fsl-package-base`'s own foreign type (X-7), an
/// inherent `impl CheckedPackage` here is E0116, so layer 5 exposes its
/// evaluator over layer 4's typestate through this trait. Both
/// `pkg.call(..)` and `CheckedPackage::call(&pkg, ..)` resolve through it.
///
/// Sealed: [`CheckedPackage`] is the one implementor.
///
/// Its callers pass admitted values. Argument values and the object
/// environment are checked here for type and closure, not for the unit bounds
/// of FSpec FR-154 "Unit bounds": a caller that builds either from external
/// input (a package read, the command line, a wire document) must check the
/// bounds at its own admission before it calls.
pub trait CheckedPackageEvaluation: family::sealed::Sealed {
    /// Evaluate one exact aggregate consuming component in the original frame.
    /// An absent optional filter is `None`.
    ///
    /// # Errors
    /// The original expression call, exact-use or native allowance refusal.
    #[allow(clippy::too_many_arguments)]
    fn evaluate_aggregate_component(
        &self,
        clause: &NodeKey,
        slot: &filament_contract_model::CheckedUseLocationSlot,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        context: Option<&filament_semantic_value::provenance::OccurrenceKey>,
    ) -> Result<Option<Evaluation>, TemporalUseFailure>;
    /// Call the named function: `function.call`, then its body. Refused
    /// `InputRefusal::UnknownFunction` for a name `function` finds
    /// but whose `callable_by_name` is `false` -- the same refusal an
    /// undeclared name gets, not a distinct one -- so this public runtime
    /// entry point cannot reach a crate-internal FR-151 synthesized dispatch
    /// candidate body or effective precondition by name any more than an
    /// ordinary checked `Expression::Call` can (`check`'s own
    /// `callable_by_name` gate, TC-196 D07's bypass this closes at the other
    /// entry point).
    ///
    /// FR-065-AC-6/ADR-013 O-11: `function` is a typed [`QualifiedName`],
    /// never a bare `&str` -- this is the layer-6 `replay` facade's executor
    /// entry for `Value`'s function family. A name this package's
    /// declarations do not resolve refuses with `UnknownFunction`, naming
    /// it; it never falls back to a display-name string comparison.
    ///
    /// FR-090: returns `Ok(Evaluation { outcome: FamilyOutcome::Evaluated(o),.
    /// . })` for the kernel evaluation outcome unchanged -- except a kernel
    /// `Refusal::CheckedInvariant`, which never reaches this `Ok` arm at all
    /// (FR-096-AC-15): S6a's own seam turns it into `Err(InternalFault)`
    /// before an `Outcome` is ever built --,
    /// `Ok(Evaluation { outcome: FamilyOutcome::FamilyEvaluated(r), .. })`
    /// for a family-owned evaluation-time result, or
    /// `Err(CallFailure::Fault(_))` for a broken S6a invariant, including
    /// that `CheckedInvariant` case -- the same three outcomes
    /// [`Self::evaluate`] returns. `location` and `losses` are the ones the
    /// `ValueFunctionFamily::evaluate` hook records in its `EvaluationEnv`
    /// (FR-090-OQ-3 ruling).
    fn call(
        &self,
        function: &QualifiedName,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// Call with owned outcome, completed-application evidence, final global
    /// totals and a bounded admitted operation ledger (FR-090, FR-484).
    /// Detaches and returns the caller's unread event capture, and leaves
    /// capture disabled on every return. Callers explicitly enable later
    /// captures. Capacity exhaustion returns a typed prefix without changing
    /// evaluation. Ordinary [`Self::call`] enables no event capture.
    fn call_observing_applications(
        &self,
        function: &QualifiedName,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        options: ApplicationObservationOptions,
    ) -> ApplicationObservation;

    /// [`Self::call`] under the caller's supplied-value `run` (FR-277): the
    /// final membership of every argument spends the run's cumulative
    /// admission budget A one event at a time and polls the run's original
    /// [`filament_exact::Cancel`]. A stop of the admission phase is
    /// [`CallFailure::Supplied`] (or [`CallFailure::UnsupportedHelper`])
    /// with zero evaluation consumption: `ctx` takes no dispatch.
    /// [`Self::call`] is this method at the
    /// default [`SuppliedLimits`] over a handle nobody cancels.
    fn call_supplied(
        &self,
        function: &QualifiedName,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        run: &mut SuppliedRun,
    ) -> Result<Evaluation, CallFailure>;

    /// Evaluate a checked expression with `arguments` for its parameters.
    ///
    /// FR-090's S6a entry point for a checked clause expression: it admits
    /// `arguments` before S6a, then returns S6a's `Ok` result unchanged --
    /// `Ok(Evaluation { outcome: FamilyOutcome::Evaluated(o), .. })` for the
    /// kernel evaluation outcome, or `Ok(Evaluation { outcome:
    /// FamilyOutcome::FamilyEvaluated(r), .. })` for a family-owned
    /// evaluation-time result (FR-090-AC-7, AC-8, AC-11, AC-12) -- and an S6a
    /// `Err(InternalFault)` as `Err(CallFailure::Fault(_))`, which is where a
    /// kernel `Refusal::CheckedInvariant` surfaces (FR-096-AC-15): it is
    /// never part of the unchanged `o` above.
    fn evaluate(
        &self,
        expression: &ExpressionRecord,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// [`Self::evaluate`] with the caller's live-occurrence bound for any
    /// applications reached from the expression.
    fn evaluate_with_session_limits(
        &self,
        expression: &ExpressionRecord,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        session: SessionLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// Evaluate a checked expression as an independent `execute` entry.
    /// This applies standalone-entry rules before evaluation, including
    /// refusing `pre(...)` expressions that require a value-family context.
    /// Implementations without a separate standalone-entry policy inherit
    /// [`Self::evaluate_with_session_limits`].
    fn evaluate_execute_expression_with_session_limits(
        &self,
        expression: &ExpressionRecord,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        session: SessionLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        self.evaluate_with_session_limits(expression, arguments, objects, session, ctx)
    }

    /// FR-390: select and evaluate one checked expression stored on a V2
    /// protocol node, admitting only the expression's exact binder sources
    /// before the shared S6a evaluator runs.
    ///
    fn evaluate_protocol_slot(
        &self,
        slot: &ProtocolSlot,
        supply: &ProtocolSupply<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ProtocolSlotEvaluation, CallFailure>;

    /// Evaluate a slot already selected by one admitted evaluation view.
    fn evaluate_selected_protocol_slot(
        &self,
        view: &fsl_package_read::evaluation_view::AdmittedEvaluationView<'_>,
        selected: &fsl_package_read::evaluation_view::SelectedProtocolTerm<'_, '_>,
        supply: &ProtocolSupply<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ProtocolSlotEvaluation, CallFailure>;

    /// FR-327 "Bounded-profile evaluation": evaluate the condition of the
    /// `holds` atom `atom` of the temporal clause `clause` over `objects`,
    /// the observation at one position, with `over` the clause's `over`
    /// parameter. Every read observes `objects`; a temporal condition has no
    /// `pre` observation. The result is S6a's, unchanged, as
    /// [`Self::evaluate`] returns it.
    ///
    /// `captures` are the values the activation the atom is read for fixed
    /// for the clause's captures, in source order (FR-860); the hidden
    /// trigger slot of an `on each` clause is bound to `over`.
    ///
    /// A node that is no `holds` atom of `clause` is an `Err` fault.
    fn evaluate_holds(
        &self,
        atom: &HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// Evaluate capture `index` of the selected package temporal clause,
    /// with the clause's `over` value and all earlier captures bound.
    fn evaluate_package_capture(
        &self,
        clause: &NodeKey,
        index: usize,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        let _ = (clause, index, over, captures, objects, ctx);
        Err(CallFailure::Fault(InternalFault::new(
            "FR-940",
            "package-capture-on-source-route",
        )))
    }

    /// Evaluate a model behaviour's holds condition with FR-107 model-read accounting.
    /// With `absent_population`, `over` is a reference to an absent instance:
    /// constants evaluate normally, field reads are undefined and lookup retains
    /// the key's population provenance (FR-125).
    #[allow(clippy::too_many_arguments)] // each value is an explicit evaluation input
    fn evaluate_model_holds(
        &self,
        atom: &HoldsAtom,
        over: Value,
        absent_population: Option<&PopulationKey>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// FR-330 Outputs, FR-283 `decisive`: [`Self::evaluate_holds`] with
    /// FR-107's witness channel kept: the result carries, beside the
    /// evaluation, each decision and each quantifier stop report on the
    /// condition's own level ([`ClauseEvaluation`]). `binders` are the object
    /// the clause's `over` parameter is bound to and the captures of the
    /// activation the atom is read for, and `observation` the identity
    /// of the observation `objects` admitted, which roots every value path.
    ///
    /// A node that is no `holds` atom of `clause` is an `Err` fault.
    fn evaluate_holds_traced(
        &self,
        atom: &HoldsAtom,
        binders: HoldsBinders<'_>,
        objects: &ObjectEnvironment,
        observation: ObservationIdentity,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseEvaluation, CallFailure>;

    /// FR-125-AC-18, FR-330: evaluate the `when` guard of the `on each`
    /// activation of the temporal clause `clause` over `objects`, the
    /// observation at one position, with the `over` parameter and the trigger
    /// binder both bound to `over`. The result is S6a's, unchanged, as
    /// [`Self::evaluate_holds`] returns it.
    ///
    /// A clause with no guard is an `Err` fault.
    fn evaluate_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// Evaluate a model behaviour's activation guard with FR-107 model-read accounting.
    /// `absent_population` applies the same absent key to both over and trigger
    /// binders, at the slots their checked form actually reads (FR-125).
    fn evaluate_model_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&PopulationKey>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_holds_for_use(
        &self,
        atom: &HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, TemporalUseFailure> {
        let _ = claim;
        self.evaluate_holds(atom, over, captures, objects, ctx)
            .map_err(TemporalUseFailure::Call)
    }

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_package_capture_for_use(
        &self,
        clause: &NodeKey,
        index: usize,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, TemporalUseFailure> {
        let _ = claim;
        self.evaluate_package_capture(clause, index, over, captures, objects, ctx)
            .map_err(TemporalUseFailure::Call)
    }

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_holds_for_use(
        &self,
        atom: &HoldsAtom,
        over: Value,
        absent_population: Option<&PopulationKey>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, TemporalUseFailure> {
        let _ = claim;
        self.evaluate_model_holds(
            atom,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            ctx,
        )
        .map_err(TemporalUseFailure::Call)
    }

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_holds_traced_for_use(
        &self,
        atom: &HoldsAtom,
        binders: HoldsBinders<'_>,
        objects: &ObjectEnvironment,
        observation: ObservationIdentity,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<ClauseEvaluation, TemporalUseFailure> {
        let _ = claim;
        self.evaluate_holds_traced(atom, binders, objects, observation, ctx)
            .map_err(TemporalUseFailure::Call)
    }

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, TemporalUseFailure> {
        let _ = claim;
        self.evaluate_guard(clause, over, objects, ctx)
            .map_err(TemporalUseFailure::Call)
    }

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&PopulationKey>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, TemporalUseFailure> {
        let _ = claim;
        self.evaluate_model_guard(
            clause,
            over,
            absent_population,
            objects,
            reference_bindings,
            ctx,
        )
        .map_err(TemporalUseFailure::Call)
    }

    /// FR-487 "Evaluating an atom": evaluate the condition of the `holds`
    /// atom `atom` of the hyper clause `clause`, with slot `k` bound from
    /// `slots[k]`, one per [`filament_checked::model::hyper::CheckedHyperClause::atom_slots`] entry. Each model
    /// read observes the component environment `components[r]`, `r` being the
    /// component recorded for the read by the checked hyper-clause's
    /// component environment. A slot bound `HyperSlot::Absent` reads as the absent-key reading
    /// of FR-125 Instancing; any number of slots may be absent.
    ///
    /// A `slots` or `components` of the wrong length, or a node that is no
    /// `holds` atom of `clause`, is an `Err` fault that takes no dispatch.
    fn evaluate_hyper_holds(
        &self,
        clause: &filament_checked::model::hyper::CheckedHyperClause,
        atom: filament_checked::model::temporal::FormulaNodeId,
        slots: Vec<crate::hyper::HyperSlot>,
        components: &[&ObjectEnvironment],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// FR-487 "Evaluating a match conjunct": evaluate conjunct `conjunct` of
    /// `part` of the hyper clause `clause` over `labels`, the label vector
    /// `StepMatch` receives for `part`. A step label is the step's transition
    /// identity, so the conjunct reads no state.
    ///
    /// An out-of-range conjunct, a `labels` of the wrong length and a label
    /// text that does not decode at its declared type are each an `Err` fault
    /// that takes no dispatch.
    fn evaluate_step_predicate(
        &self,
        clause: &filament_checked::model::hyper::CheckedHyperClause,
        part: crate::hyper::MatchPart,
        conjunct: usize,
        labels: &[crate::hyper::StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure>;

    /// FR-107: evaluate one checked state clause over `observations`
    /// (FR-106's `AdmittedObservations`), the `ProtocolClause` S6a family's
    /// entry point beside [`Self::call`]'s `Value` one.
    ///
    /// Refuses `InputRefusal::UnknownClause` (naming `clause`) when the name
    /// resolves to no state clause, or `InputRefusal::ObservationsMismatch`
    /// when `observations` were admitted for a different clause, in either
    /// case without taking a dispatch.
    ///
    /// FR-265: the result carries, beside the evaluation, what the
    /// evaluation recorded on the claim's own level: each decision and each
    /// quantifier stop report ([`ClauseEvaluation`]).
    #[implements("FR-107-AC-23")]
    fn evaluate_clause(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseEvaluation, CallFailure> {
        self.evaluate_clause_with_observation(clause, observations, ctx, None)
    }

    /// Evaluate once with explicit additional native consequent observation.
    /// Observation denial never changes semantic evaluation or its context.
    #[implements("FR-107-AC-21", "FR-107-AC-22", "FR-107-AC-23")]
    fn evaluate_clause_observed(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        ctx: &mut EvalContext<'_>,
        limits: ConsequentObservationLimits,
    ) -> Result<ClauseEvaluation, CallFailure> {
        self.evaluate_clause_with_observation(clause, observations, ctx, Some(limits))
    }

    /// Shared implementation of the ordinary and observed clause entries.
    #[implements("FR-107-AC-21", "FR-107-AC-22", "FR-107-AC-23")]
    fn evaluate_clause_with_observation(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        ctx: &mut EvalContext<'_>,
        limits: Option<ConsequentObservationLimits>,
    ) -> Result<ClauseEvaluation, CallFailure>;

    /// FR-107 "Clause sets": evaluate `clauses`, the state clauses of one
    /// invocation, one object or one state, each over its own admitted
    /// observations and under the one `ctx`, and report the entries together
    /// with their combined outcome (FR-120).
    ///
    /// Invariants come first, then preconditions, then postconditions, each
    /// group in ascending name order. The preconditions stop at the first one
    /// that is not `Completed(true)` (FR-006's short-circuit): the ones after
    /// it are not evaluated. Postconditions are evaluated only
    /// when every precondition is `Completed(true)`. Refuses as
    /// [`Self::evaluate_clause`] does for an unknown clause or mismatched
    /// observations, before evaluating any clause.
    fn evaluate_clause_set(
        &self,
        clauses: &[(
            QualifiedName,
            &fsl_semantics::model::observation::AdmittedObservations,
        )],
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseSetEvaluation, CallFailure>;

    /// FR-366: evaluate every type-level invariant of this package once for
    /// every value of its type that `observations` reach, under the one
    /// `ctx` for all of them. A false result is a logical violation
    /// located by its FSpec FR-207 runtime value path; a stop (a value limit
    /// or cancellation) ends the evaluation with no result for the invariant
    /// it interrupted.
    /// The originating request's `owner` funds typed path ordering and is
    /// shared by every invariant selection belonging to that request.
    ///
    /// The observations name no clause: `current` supplies the objects and
    /// their members, `parameters`, `result` and the observation of the
    /// invocation supply the invocation's values, and a state machine's
    /// context is the receiver of each side of the invocation.
    fn evaluate_value_invariants(
        &self,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        ctx: &mut EvalContext<'_>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure>;

    /// FR-652: evaluate every type invariant over the reachable values in one
    /// admitted current snapshot, using FR-366 ordering and the supplied context.
    /// Path ordering uses the same output owner across the originating request.
    fn evaluate_current_value_invariants(
        &self,
        current: &fsl_semantics::model::observation::Observation,
        ctx: &mut EvalContext<'_>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure>;

    /// FR-652: evaluate a no-clause value-invariant request over its current
    /// snapshot and optional admitted invocation values.
    /// Path ordering uses the same output owner across the originating request.
    fn evaluate_value_invariant_selection(
        &self,
        observations: &fsl_semantics::model::observation::ValueInvariantObservations,
        ctx: &mut EvalContext<'_>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure>;

    /// FR-268 (ADR-031 SW-13): check that `claim` separates the state
    /// clause `clause` over `observations`, evaluated under `ctx`: step 1
    /// resolves the claim's quantifier to a `forall` or `exists` node of the
    /// clause's claim reached through `let` bodies, `if` branches, `not`
    /// and the operands of `and`, `or` and `implies`; step 2 evaluates its
    /// domain in the clause's bindings and the `let` bindings on that path;
    /// step 3 reads the element at the claim's index and compares its value
    /// path and value; step 4 evaluates the body once with the binder bound
    /// to it.
    ///
    /// Refuses as [`Self::evaluate_clause`] does for an unknown clause or
    /// mismatched observations.
    fn check_separation(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        claim: WitnessClaim<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Separation, CallFailure>;

    /// FR-115: check `invocation` (admitted by FR-106's checks 1 and 3 to
    /// 10) against the operation frame whose frame node identity is
    /// `frame`, through the `ProtocolClause` S6a family's `evaluate` hook.
    ///
    /// Refuses `InputRefusal::ObservationsMismatch` when `invocation` was
    /// admitted for a different frame, without taking a dispatch. A frame
    /// identity this package does not resolve is `Err(CallFailure::Fault)`
    /// naming S6a, as for every S6a key.
    fn evaluate_frame(
        &self,
        frame: NodeKey,
        invocation: &fsl_semantics::model::observation::AdmittedInvocation<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<FrameEvaluation, CallFailure>;

    /// FR-230 "Collection-valued writes": over `observations`, the
    /// collection the postcondition `clause`'s top-level conjunct
    /// `self.field = E` writes, `E` checked as `written`, and the
    /// provenance of each of its slots. `None` when the clause has no such
    /// conjunct.
    ///
    /// Refuses as [`Self::evaluate_clause`] does for an unknown clause or
    /// mismatched observations.
    fn evaluate_collection_write(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        field: &str,
        written: &filament_checked::model::timed::CheckedClockWritten,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<collection_write::WrittenCollection>, CallFailure>;
}

mod admitted_view_sealed {
    pub trait Sealed {}
}

impl admitted_view_sealed::Sealed
    for fsl_package_read::evaluation_view::AdmittedEvaluationView<'_>
{
}

/// Protocol-slot evaluation through an admitted package view.
///
/// The view resolves a borrowed term handle before delegating to the same
/// `CheckedPackage` protocol-slot evaluator used for in-process calls.
/// A fsl-eval consumer also cannot mint that package-owned handle:
///
/// ```compile_fail,E0451
/// use fsl_package::{AdmittedEvaluationView, TermHandle};
/// use filament_exact::NodeKey;
/// fn direct(view: &AdmittedEvaluationView<'_>, node: NodeKey) {
///     let _ = TermHandle { view, node, body: todo!() };
/// }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package_read::evaluation_view::TermHandle;
/// use fsl_semantics::source::{CheckedBody, CheckedNode};
/// fn from_checked(node: &CheckedNode<'_>, term: &CheckedBody) {
///     let _: TermHandle<'_, '_> = node.into();
///     let _: TermHandle<'_, '_> = term.into();
/// }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package_read::evaluation_view::TermHandle;
/// use filament_exact::NodeKey;
/// fn from_node(node: NodeKey) { let _: TermHandle<'_, '_> = node.into(); }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package_read::evaluation_view::TermHandle;
/// use fsl_package_read::source_read::AdmittedPackageRead;
/// fn from_read(read: &AdmittedPackageRead<'_>) { let _: TermHandle<'_, '_> = read.into(); }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package_read::evaluation_view::TermHandle;
/// use fsl_semantics::library::ImportView;
/// fn from_import(view: &ImportView) { let _: TermHandle<'_, '_> = view.into(); }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package_read::evaluation_view::TermHandle;
/// fn from_bytes(bytes: &[u8]) { let _: TermHandle<'_, '_> = bytes.into(); }
/// fn from_integer(value: usize) { let _: TermHandle<'_, '_> = value.into(); }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package::{AdmittedEvaluationView, TermHandle};
/// fn from_view(view: &AdmittedEvaluationView<'_>) { let _: TermHandle<'_, '_> = view.into(); }
/// ```
pub trait AdmittedEvaluationViewEvaluation: admitted_view_sealed::Sealed {
    /// Evaluate one protocol slot selected through this exact admitted view.
    ///
    fn evaluate_protocol_slot(
        &self,
        slot: &ProtocolSlot,
        supply: &ProtocolSupply<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ProtocolSlotEvaluation, CallFailure>;
}

impl AdmittedEvaluationViewEvaluation
    for fsl_package_read::evaluation_view::AdmittedEvaluationView<'_>
{
    fn evaluate_protocol_slot(
        &self,
        slot: &ProtocolSlot,
        supply: &ProtocolSupply<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ProtocolSlotEvaluation, CallFailure> {
        if let Some(filament_semantic_value::admission::ObservationAdmission::Admitted(
            observation,
        )) = supply.observation
        {
            if !observation.is_for_view(self) {
                return Err(protocol_slot::resolve::refused(
                    "invalid_model_binding",
                    "wrong-model-selection",
                    CallAdmissionLocus::Binder(slot.node.clone()),
                ));
            }
        }
        let descriptor = fsl_package_read::ProtocolSlotDescriptor::new(
            slot.node.clone(),
            slot.member.clone(),
            slot.index,
        );
        let selected = self
            .select_protocol_slot(
                &descriptor,
                &bare::slot_read_bounds(ctx.bounds()),
                ctx.builder(),
            )
            .map_err(protocol_slot::resolve::selection_failure)?;
        selected
            .root()
            .package()
            .evaluate_selected_protocol_slot(self, &selected, supply, ctx)
    }
}

/// What evaluating one state clause over its admitted observations reads
/// (FR-107): the resolved declaration, the clause's own and pre object
/// environments, the `self`/`result`/parameter bindings in slot order, and
/// a fresh trail naming the observations (FR-265).
struct ClauseSetup<'a> {
    declaration: &'a filament_checked::model::state_clause::CheckedStateClause,
    current: &'a ObjectEnvironment,
    pre: Option<&'a ObjectEnvironment>,
    bindings: Vec<Value>,
    reference_origins: Vec<ReferenceOrigins>,
    trail: s6a::separation::Trail,
    receiver_path: Option<s6a::separation::RuntimeValuePath>,
}

/// FR-107: the state clause `clause` names, when `observations` were
/// admitted for it. Refuses `UnknownClause` or `ObservationsMismatch`
/// before any dispatch.
fn resolve_clause<'a>(
    package: &'a CheckedPackage,
    clause: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
) -> Result<&'a filament_checked::model::state_clause::CheckedStateClause, CallFailure> {
    let name = clause
        .as_unqualified()
        .ok_or_else(|| InputRefusal::UnknownClause(clause.render_double_colon()))?;
    let declaration = package
        .checked()
        .state_clause(name)
        .ok_or_else(|| InputRefusal::UnknownClause(clause.render_double_colon()))?;
    if *declaration.identity() != observations.clause {
        return Err(InputRefusal::ObservationsMismatch.into());
    }
    Ok(declaration)
}

impl<'a> ClauseSetup<'a> {
    fn of(
        package: &'a CheckedPackage,
        clause: &QualifiedName,
        observations: &'a fsl_semantics::model::observation::AdmittedObservations,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, CallFailure> {
        let declaration = resolve_clause(package, clause, observations)?;
        let names: Vec<String> = declaration
            .parameters()
            .iter()
            .map(|(name, _)| name.clone())
            .collect();
        let ClauseBinding {
            current,
            pre,
            bindings,
            reference_origins,
            trail,
            receiver_path,
        } = bind_clause(
            declaration.observation(),
            &names,
            declaration.binds_result(),
            observations,
            ctx,
        )?;
        Ok(Self {
            declaration,
            current,
            pre,
            bindings,
            reference_origins,
            trail,
            receiver_path,
        })
    }
}

/// What one state clause's evaluation binds over its admitted observations
/// (FR-107): the clause's own observation and the pre one, the slot values,
/// and the trail and receiver path that root its value paths.
pub(super) struct ClauseBinding<'a> {
    pub(super) current: &'a ObjectEnvironment,
    pub(super) pre: Option<&'a ObjectEnvironment>,
    pub(super) bindings: Vec<Value>,
    pub(super) reference_origins: Vec<ReferenceOrigins>,
    pub(super) trail: s6a::separation::Trail,
    pub(super) receiver_path: Option<s6a::separation::RuntimeValuePath>,
}

/// A bounded copy of the observed value bound at clause slot `slot`; a stop
/// of the copy is the stop of admitting that slot's argument.
fn copy_binding(value: &Value, slot: usize, ctx: &EvalContext<'_>) -> Result<Value, CallFailure> {
    value
        .checked_copy(ctx.bounds())
        .map_err(|stop| bare::call_stop(slot, stop))
}

/// FR-107: bind a state clause whose reads take `observation`, whose slot
/// names are `parameters` (`self` first, then `result` when
/// `binds_result`, then the operation's parameters), over `observations`.
/// Both routes bind through here: the source route from its checked
/// declaration, the package route from the clause's admitted node (FR-940).
pub(super) fn bind_clause<'a>(
    observation: filament_checked::model::observation::Observation,
    parameters: &[String],
    binds_result: bool,
    observations: &'a fsl_semantics::model::observation::AdmittedObservations,
    ctx: &EvalContext<'_>,
) -> Result<ClauseBinding<'a>, CallFailure> {
    // The clause's own observation (FR-107): `current` for an
    // invariant, `post` for a postcondition, and `pre` for a
    // precondition, which reads every model read there and never the
    // post side (FR-104, FR-106), whether selected by `PreCall` or by
    // `Invocation`.
    let current = match observation {
        filament_checked::model::observation::Observation::Current => observations.current.as_ref(),
        filament_checked::model::observation::Observation::Post => observations.post.as_ref(),
        filament_checked::model::observation::Observation::Pre => observations.pre.as_ref(),
    }
    .ok_or_else(|| {
        CallFailure::Fault(InternalFault::new(
            "S6a",
            "clause-observations-missing-the-clause-observation",
        ))
    })?;

    let mut bindings = Vec::with_capacity(parameters.len());
    bindings.push(Value::Reference(observations.self_object.clone()));
    let mut remaining = parameters.get(1..).unwrap_or(&[]).iter();
    // FR-104 "Behavior": slot 1 is `result` exactly when the checker's
    // own typed `binds_result` says so (FR-064's string-edge
    // rule) -- never decided here by comparing a parameter's name.
    if binds_result {
        remaining.next();
        let result = observations.result.as_ref().ok_or_else(|| {
            CallFailure::Fault(InternalFault::new("S6a", "postcondition-result-missing"))
        })?;
        bindings.push(copy_binding(result, bindings.len(), ctx)?);
    }
    for parameter in remaining {
        let (_, value) = observations
            .parameters
            .iter()
            .find(|(name, _)| name == parameter)
            .ok_or_else(|| {
                CallFailure::Fault(InternalFault::new("S6a", "clause-parameter-not-admitted"))
            })?;
        bindings.push(copy_binding(value, bindings.len(), ctx)?);
    }
    let mut reference_origins: Vec<ReferenceOrigins> =
        vec![ReferenceOrigins::default(); bindings.len()];
    if let Some(population) = &observations.self_population {
        reference_origins[0] =
            ReferenceOrigins::from_occurrences(vec![ProtocolReferenceOccurrence {
                path: Vec::new(),
                population: population.clone(),
            }])
            .with_locus(fsl_semantics::model::object_environment::ReferenceOriginLocus::Receiver);
    }
    let mut remaining = parameters.get(1..).unwrap_or(&[]).iter();
    let mut index = 1;
    if binds_result {
        remaining.next();
        reference_origins[index] = observations.value_origins.result.clone();
        index += 1;
    }
    for name in remaining {
        reference_origins[index] = observations
            .value_origins
            .parameters
            .get(name)
            .cloned()
            .unwrap_or_default();
        index += 1;
    }
    let pre = observations
        .pre
        .as_ref()
        .map(|observation| s6a::separation::observation_identity(&observation.identity));
    // The clause's own observation names its value paths: the pre
    // snapshot for a precondition (FR-104).
    let own = s6a::separation::observation_identity(&current.identity);
    let invocation = observations
        .invocation
        .as_ref()
        .map(s6a::separation::observation_identity);
    let mut trail = s6a::separation::Trail::new(own.clone(), pre);
    trail.receiver = Some(observations.self_object.clone());
    trail.receiver_pre = observations.receiver_pre.clone();
    // FR-107 "The receiver path": `self` is rooted at its declared
    // object identity when it has one, and at the invocation's receiver
    // binding when it is a context; a context with no invocation has no
    // path.
    let receiver_subject = match observations.self_kind {
        SelfKind::Object => Some(s6a::separation::ValuePathSubject::Object(
            observations.self_object.clone(),
        )),
        SelfKind::Context => {
            trail.receiver_invocation = invocation.clone();
            trail.receiver_unlocated = invocation.is_none();
            invocation
                .clone()
                .map(|invocation| s6a::separation::ValuePathSubject::Invocation {
                    invocation: s6a::separation::InvocationIdentity::Observation(invocation),
                    binding: s6a::separation::InvocationBinding::Receiver,
                })
        }
    };
    let binding = |binding: s6a::separation::InvocationBinding| {
        invocation
            .clone()
            .map(|invocation| s6a::separation::ValuePathSubject::Invocation {
                invocation: s6a::separation::InvocationIdentity::Observation(invocation),
                binding,
            })
    };
    trail.bindings.push(receiver_subject.clone());
    let mut remaining_slots = parameters.get(1..).unwrap_or(&[]).iter();
    if binds_result {
        remaining_slots.next();
        trail
            .bindings
            .push(binding(s6a::separation::InvocationBinding::Result));
    }
    for parameter in remaining_slots {
        trail
            .bindings
            .push(binding(s6a::separation::InvocationBinding::Parameter(
                parameter.clone(),
            )));
    }
    let receiver_path = receiver_subject.map(|subject| s6a::separation::RuntimeValuePath {
        observation: own,
        subject,
        steps: Vec::new(),
    });
    Ok(ClauseBinding {
        current: &current.environment,
        pre: observations
            .pre
            .as_ref()
            .map(|observation| &observation.environment),
        bindings,
        reference_origins,
        trail,
        receiver_path,
    })
}

/// FR-268 step 1 (ADR-031 SW-13): resolve `quantifier` in `graph` to a
/// `forall` or `exists` node of `clause`'s claim, reached from the claim's
/// root through `let` bodies, `if` branches, `not` and the operands of
/// `and`, `or` and `implies` -- the nodes a decision path passes (SW-2), so
/// no binder of an enclosing quantifier is in scope (SW-4). Returns the
/// `let` nodes on the path, outermost first, and the quantifier node.
/// `None` when the occurrence names no node of the package, a node of
/// another declaration, or a node not reached that way.
fn resolve_quantifier<'g>(
    graph: &'g filament_checked::CheckedGraph,
    clause: &'g filament_checked::model::state_clause::CheckedStateClause,
    quantifier: &filament_semantic_value::provenance::OccurrenceKey,
) -> Option<(
    Vec<filament_checked::CheckedNode<'g>>,
    filament_checked::CheckedNode<'g>,
)> {
    let key = quantifier.node();
    let location = graph.occurrences().resolve(key, quantifier.origin())?;
    let applies_quantify = graph
        .semantic_graph()
        .node(key)
        .and_then(|node| node.application())
        == Some(filament_checked::model::semantic_graph::Operator::Quantify);
    if !applies_quantify {
        return None;
    }
    // Depth-first over the decision-path node kinds, each pending node with
    // the `let` nodes above it.
    let mut pending = vec![(clause.body().root(), Vec::new())];
    while let Some((node, lets)) = pending.pop() {
        match node.kind() {
            NodeKind::Query {
                visit: Visit::Forall | Visit::Exists,
                ..
            } if node.location() == location => return Some((lets, node)),
            NodeKind::Let { body, .. } => {
                let mut inner = lets;
                inner.push(node);
                pending.push((node.at(*body), inner));
            }
            NodeKind::If {
                then, otherwise, ..
            } => {
                pending.push((node.at(*then), lets.clone()));
                pending.push((node.at(*otherwise), lets));
            }
            NodeKind::Not(operand) => pending.push((node.at(*operand), lets)),
            NodeKind::Connective(_, _, left, right) => {
                pending.push((node.at(*left), lets.clone()));
                pending.push((node.at(*right), lets));
            }
            // Every other node ends a decision path (ADR-031 SW-2).
            _ => {}
        }
    }
    None
}

/// The failure of a session run, with a broken body invariant carried as
/// [`CallFailure::Fault`]. The session returns it as the body failure
/// `Fault`; every reader of this crate's calls takes it as the fault it is.
/// Every other failure is returned unchanged.
fn session_failure(failure: CallFailure) -> CallFailure {
    match failure {
        CallFailure::Body(body) => match *body {
            BodyFailure::Fault(fault) => CallFailure::Fault(fault),
            other => other.into(),
        },
        other => other,
    }
}

/// How [`evaluate_expression`] enters an expression.
#[derive(Clone, Copy)]
struct Entry {
    /// Admit the object environment at entry. The one caller that does not
    /// is [`evaluate_over_admitted_environment`].
    admit_environment: bool,
    /// Refuse an expression that reads `pre` outside the value family.
    reject_pre_outside_value_family: bool,
}

/// [`CheckedPackageEvaluation::evaluate`], entering as `entry` states.
#[implements("FR-279-AC-6", "FR-403-AC-13")]
fn evaluate_expression(
    package: &CheckedPackage,
    expression: &ExpressionRecord,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    session_limits: SessionLimits,
    ctx: &mut EvalContext<'_>,
    entry: Entry,
) -> Result<Evaluation, CallFailure> {
    let Entry {
        admit_environment,
        reject_pre_outside_value_family,
    } = entry;
    if !expression.is_from_graph(package.checked()) {
        return Err(protocol_slot::resolve::refused(
            "invalid_runtime_input",
            "foreign-checked-expression",
            CallAdmissionLocus::Member {
                name: "checked-expression".to_owned(),
                index: None,
            },
        ));
    }
    if reject_pre_outside_value_family && expression_has_pre(expression) {
        return Err(CallFailure::Fault(InternalFault::new(
            "filament-eval",
            "outside-value-family",
        )));
    }
    let mut run = SuppliedRun::new(
        SuppliedLimits::default(),
        ctx.bounds().clone(),
        ctx.builder().clone(),
    )
    .map_err(CallFailure::Supplied)?;
    let types = package.checked().scope().types();
    if admit_environment {
        admit_arguments(
            expression.term().parameters(),
            &arguments,
            objects,
            types,
            &mut run,
            ctx.bounds(),
            ctx.builder(),
        )?;
    } else {
        admit_argument_values(
            expression.term().parameters(),
            &arguments,
            objects,
            types,
            &mut run,
        )?;
    }
    // An expression root takes no application step unless it reaches an
    // application (FR-262).
    let peak_live_occurrences = Arc::new(AtomicU64::new(0));
    let mut registry = Registry::new(
        PackageClosure::<&CheckedPackage, &ExpressionRecord>::pre_admitted_with_session_limits(
            package,
            session_limits,
            Arc::clone(&peak_live_occurrences),
        ),
    );
    let mut evaluation = registry
        .begin_expression(
            expression,
            arguments,
            session_limits,
            objects,
            ctx.exec_mut(),
        )?
        .run()
        .map_err(session_failure)?;
    evaluation.peak_live_occurrences = evaluation
        .peak_live_occurrences
        .max(peak_live_occurrences.load(Ordering::Relaxed));
    Ok(evaluation)
}

#[implements("FR-279-AC-6", "FR-403-AC-13")]
fn expression_has_pre(expression: &ExpressionRecord) -> bool {
    use filament_checked::node::NodeKind;

    let mut pending = vec![expression.term().body().root()];
    while let Some(node) = pending.pop() {
        if matches!(node.kind(), NodeKind::Pre(_)) {
            return true;
        }
        pending.extend(node.children());
    }
    false
}

/// Evaluate the clause function of an authored source operation contract
/// clause over a checked package, selected by its checked operation anchor:
/// the source route's form of [`evaluate_bare_source_operation_clause`]
/// (FR-531). A value loss or stop is located in the clause function's body, as
/// on the bytes route, and the call takes no application step of its own.
/// [`CheckedPackageEvaluation::evaluate_clause`] instead evaluates the clause
/// as a state clause and locates in it.
///
/// # Errors
///
/// The selection, argument admission or evaluator failure, as the bytes-only
/// entry reports it.
#[implements("FR-531-AC-40")]
pub fn evaluate_source_operation_clause(
    package: &CheckedPackage,
    anchor: &NodeKey,
    clause: &fsl_package_read::SourceOperationClause,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, CallFailure> {
    let function = fsl_package_read::source_operation::select_source_operation_clause(
        package,
        anchor,
        clause,
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(protocol_slot::resolve::selection_failure)?;
    let graph = package.checked();
    admit_arguments_under(
        function.parameters(),
        &arguments,
        objects,
        graph.scope().types(),
        ctx.bounds(),
        ctx.builder(),
    )?;
    let evaluator_formed_units = function.formed_units();
    Machine::new(
        graph.scope(),
        graph,
        Some(package.clock_declaration_table()),
        objects,
        ctx,
        graph.dispatch_tables(),
    )
    .with_formed_units(evaluator_formed_units)
    .run(function.body(), function.slots(), arguments)
    .map_err(CallFailure::Fault)
}

/// Call a checked package under an explicit live-occurrence session bound.
/// Argument admission and evaluation use the supplied run and context exactly
/// as [`CheckedPackageEvaluation::call_supplied`] does.
pub fn call_checked_package_with_session_limits(
    package: &CheckedPackage,
    function: &QualifiedName,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    ctx: &mut EvalContext<'_>,
    run: &mut SuppliedRun,
    session_limits: SessionLimits,
) -> Result<Evaluation, CallFailure> {
    let name = function
        .as_unqualified()
        .ok_or_else(|| InputRefusal::UnknownFunction(function.render_double_colon()))?;
    let callable = package
        .checked()
        .functions()
        .callable(name)
        .ok_or_else(|| InputRefusal::UnknownFunction(function.render_double_colon()))?;
    admit_arguments(
        callable.parameters(),
        &arguments,
        objects,
        package.checked().scope().types(),
        run,
        ctx.bounds(),
        ctx.builder(),
    )?;
    // FR-401: the session owns this call's application stack and runs on the
    // same execution the supplied-value run was admitted against.
    let peak_live_occurrences = Arc::new(AtomicU64::new(0));
    let mut registry = Registry::new(
        PackageClosure::<&CheckedPackage, &ExpressionRecord>::pre_admitted_with_session_limits(
            package,
            session_limits,
            Arc::clone(&peak_live_occurrences),
        ),
    );
    let mut evaluation = registry
        .begin_call(
            callable.identity().clone(),
            arguments,
            session_limits,
            objects,
            ctx.exec_mut(),
        )?
        .run()
        .map_err(session_failure)?;
    evaluation.peak_live_occurrences = evaluation
        .peak_live_occurrences
        .max(peak_live_occurrences.load(Ordering::Relaxed));
    Ok(evaluation)
}

/// [`CheckedPackageEvaluation::evaluate`] over an environment FR-106 admitted
/// against this package's own declarations (a snapshot position of an
/// observed trace): the arguments are admitted, the environment is not walked
/// again, and every attribute read still admits its own slot. An observed
/// window reads several expressions at every position, so admitting the
/// whole environment on each read would cost O(environment) per read.
pub(crate) fn evaluate_over_admitted_environment(
    package: &CheckedPackage,
    expression: &ExpressionRecord,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, CallFailure> {
    evaluate_expression(
        package,
        expression,
        arguments,
        objects,
        ctx.session_limits(),
        ctx,
        Entry {
            admit_environment: false,
            reject_pre_outside_value_family: false,
        },
    )
}

/// Evaluate one hyper atom with the model subject's reference table for each
/// trace component. The component table is selected by the checked
/// `component_reads` entry of a reference-literal location.
pub(crate) fn evaluate_hyper_holds_with_component_bindings(
    package: &CheckedPackage,
    clause: &filament_checked::model::hyper::CheckedHyperClause,
    atom: filament_checked::model::temporal::FormulaNodeId,
    slots: Vec<crate::hyper::HyperSlot>,
    components: &[&ObjectEnvironment],
    reference_bindings: &[&crate::simulation::model::ReferenceBindings],
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, CallFailure> {
    evaluate_hyper_holds_inner(
        package,
        clause,
        atom,
        slots,
        components,
        Some(reference_bindings),
        ctx,
    )
}

fn evaluate_hyper_holds_inner(
    package: &CheckedPackage,
    clause: &filament_checked::model::hyper::CheckedHyperClause,
    atom: filament_checked::model::temporal::FormulaNodeId,
    slots: Vec<crate::hyper::HyperSlot>,
    components: &[&ObjectEnvironment],
    reference_bindings: Option<&[&crate::simulation::model::ReferenceBindings]>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, CallFailure> {
    let fault = |invariant| CallFailure::Fault(InternalFault::new("S6a", invariant));
    let condition = clause
        .condition(atom)
        .ok_or_else(|| fault("hyper-atom-resolved-by-clause"))?;
    let count = condition.slots();
    let reads = condition.components();
    if slots.len() != clause.atom_slots().len() {
        return Err(fault("hyper-atom-binds-one-value-per-slot"));
    }
    if components.len() != clause.quantifiers().len() {
        return Err(fault("hyper-atom-observes-one-state-per-trace"));
    }
    let Some(first) = components.first().copied() else {
        return Err(fault("hyper-atom-observes-one-state-per-trace"));
    };
    let mut machine = Machine::new(
        package.checked().scope(),
        package.checked(),
        Some(package.clock_declaration_table()),
        first,
        ctx,
        package.checked().dispatch_tables(),
    )
    .with_components(evaluate::ComponentReads {
        environments: components,
        pre_environments: None,
        reads,
        observations: None,
    });
    if let Some(reference_bindings) = reference_bindings {
        machine = machine.with_component_reference_bindings(reference_bindings);
    }
    let mut values = Vec::with_capacity(slots.len());
    for (slot, binding) in slots.into_iter().enumerate() {
        match binding {
            crate::hyper::HyperSlot::Bound(value) => values.push(value),
            crate::hyper::HyperSlot::Absent { key, population } => {
                machine =
                    machine.with_absent_key(slot, population.as_str().to_owned(), key.clone());
                values.push(Value::Reference(key));
            }
        }
    }
    machine
        .run(condition.body().root(), count, values)
        .map_err(CallFailure::Fault)
}

/// Original source clause admission, S6a dispatch and raw result adapter.
#[implements("FR-1040-AC-13", "FR-262-AC-14", "FR-107-AC-23")]
#[implements("FR-940-AC-78", "FR-380-AC-7")]
pub(crate) fn evaluate_source_clause_with_observation(
    package: &CheckedPackage,
    clause: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    types: Option<&TypeEnvironment>,
    session: SessionLimits,
    ctx: &mut EvalContext<'_>,
    limits: Option<ConsequentObservationLimits>,
) -> Result<ClauseEvaluation, CallFailure> {
    evaluate_source_clause(
        package,
        clause,
        observations,
        types,
        session,
        ctx,
        ClauseObservationOptions {
            consequents: limits,
            named_sum_observation: None,
            row_field: None,
            reference_bindings: None,
        },
    )
}

#[cfg(feature = "test-support")]
pub use evaluate::PreparedNamedPopulation;
pub use evaluate::{NamedSumObserver, NamedSumSite};

struct ClauseObservationOptions<'a> {
    consequents: Option<ConsequentObservationLimits>,
    named_sum_observation: Option<evaluate::NamedSumObservation<'a>>,
    row_field: Option<&'a RowFieldRead<'a>>,
    reference_bindings: Option<&'a crate::simulation::model::ReferenceBindings>,
}

pub(crate) fn evaluate_source_clause_on_rows(
    package: &CheckedPackage,
    clause: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    types: &TypeEnvironment,
    row_field: &RowFieldRead<'_>,
    reference_bindings: &crate::simulation::model::ReferenceBindings,
    ctx: &mut EvalContext<'_>,
) -> Result<ClauseEvaluation, CallFailure> {
    evaluate_source_clause(
        package,
        clause,
        observations,
        Some(types),
        ctx.session_limits(),
        ctx,
        ClauseObservationOptions {
            consequents: None,
            named_sum_observation: None,
            row_field: Some(row_field),
            reference_bindings: Some(reference_bindings),
        },
    )
}

pub(crate) use bare::evaluate_package_clause_on_rows;

/// Evaluate the original checked clause with a read-only diagnostic observer.
/// Only its selected, bounded current-state sum can call the observer.
///
/// # Errors
/// The native clause evaluation's original failure.
#[implements("FR-1077-AC-1", "FR-1077-AC-2")]
pub fn evaluate_clause_observing_named_sum(
    package: &CheckedPackage,
    clause: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    ctx: &mut EvalContext<'_>,
    site: NamedSumSite<'_>,
    observer: &dyn NamedSumObserver,
) -> Result<ClauseEvaluation, CallFailure> {
    let named_sum_observation = (observations.current.is_some()
        && observations.pre.is_none()
        && observations.post.is_none()
        && observations.invocation.is_none())
    .then_some(evaluate::NamedSumObservation::Diagnostic { site, observer });
    evaluate_source_clause(
        package,
        clause,
        observations,
        None,
        ctx.session_limits(),
        ctx,
        ClauseObservationOptions {
            consequents: None,
            named_sum_observation,
            row_field: None,
            reference_bindings: None,
        },
    )
}

/// Prepare an experimental lookup projection for a checked current-view sum.
///
/// The byte ceiling funds an isolated workspace. An ineligible view or
/// declined workspace leaves the original source evaluator available.
#[cfg(feature = "test-support")]
pub fn prepare_named_population<'a>(
    package: &'a CheckedPackage,
    clause: &QualifiedName,
    observations: &'a fsl_semantics::model::observation::AdmittedObservations,
    site: NamedSumSite<'a>,
    workspace_bytes: u64,
    cancel: &filament_exact::Cancel,
) -> Option<PreparedNamedPopulation<'a>> {
    if cancel.cause().is_some()
        || observations.pre.is_some()
        || observations.post.is_some()
        || observations.invocation.is_some()
        || !site.matches_clause(resolve_clause(package, clause, observations).ok()?)
    {
        return None;
    }
    let current = observations.current.as_ref()?;
    PreparedNamedPopulation::prepare(
        site,
        &current.environment,
        package.checked().scope().types(),
        workspace_bytes,
        cancel,
    )
}

/// Exercise the experimental prepared lookup projection in a test.
///
/// The second component counts reached reads that used a cached slot. This
/// test entry can differ from native evaluation at cancellation boundaries.
#[cfg(feature = "test-support")]
pub fn evaluate_clause_with_prepared_named_population(
    package: &CheckedPackage,
    clause: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    ctx: &mut EvalContext<'_>,
    view: &PreparedNamedPopulation<'_>,
) -> (Result<ClauseEvaluation, CallFailure>, usize) {
    let hits = std::cell::Cell::new(0);
    let prepared = (observations.current.is_some()
        && observations.pre.is_none()
        && observations.post.is_none()
        && observations.invocation.is_none())
    .then_some(evaluate::NamedSumObservation::Prepared { view, hits: &hits });
    let result = evaluate_source_clause(
        package,
        clause,
        observations,
        None,
        ctx.session_limits(),
        ctx,
        ClauseObservationOptions {
            consequents: None,
            named_sum_observation: prepared,
            row_field: None,
            reference_bindings: None,
        },
    );
    (result, hits.get())
}

fn evaluate_source_clause(
    package: &CheckedPackage,
    clause: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    types: Option<&TypeEnvironment>,
    session: SessionLimits,
    ctx: &mut EvalContext<'_>,
    options: ClauseObservationOptions<'_>,
) -> Result<ClauseEvaluation, CallFailure> {
    let mut setup = ClauseSetup::of(package, clause, observations, ctx)?;
    setup.trail.consequents = options.consequents.map(ConsequentObservation::new);
    let named_sum_observation = options
        .named_sum_observation
        .filter(|observation| observation.site().matches_clause(setup.declaration));
    let identity = setup.declaration.identity();
    // FR-380-AC-7: an observation listing more objects of a bounded
    // population the clause ranges over than its maximum refuses before
    // any dispatch, whether or not a `reaches` of the body is evaluated.
    let bounds = match population::authored(setup.declaration.population_bounds(), observations)
        .map_err(CallFailure::Fault)?
    {
        population::Preflight::Passed(bounds) => bounds,
        population::Preflight::Refused(refusal) => {
            return Ok(population::clause_refusal(
                ctx,
                refusal,
                setup.trail,
                setup.receiver_path,
            ));
        }
    };
    let mut env = s6a::protocol_clause::ProtocolClauseEnv::new(
        package,
        Some(setup.declaration),
        setup.current,
        setup.pre,
        setup.bindings,
        setup.trail,
        session,
    )
    .with_type_environment(types)
    .with_row_field(options.row_field)
    .with_reference_bindings(options.reference_bindings)
    .with_checked_population_bounds(bounds)
    .with_named_sum_observation(named_sum_observation)
    .with_reference_origins(setup.reference_origins);
    let evaluation = evaluate_declaration(
        S6aFamilyKind::ProtocolClause,
        identity,
        EvaluationTarget::ProtocolClause(&mut env),
        ctx,
    )
    .map_err(CallFailure::Fault)?;
    let trail = env.trail.take().ok_or_else(|| {
        CallFailure::Fault(InternalFault::new(
            "S6a",
            "clause-evaluation-environment-carries-a-trail",
        ))
    })?;
    Ok(ClauseEvaluation::new(
        evaluation,
        trail,
        setup.receiver_path,
    ))
}

/// [`CheckedPackageEvaluation::evaluate_clause`] under a live-occurrence bound
/// the caller supplies.
///
/// # Errors
/// As [`CheckedPackageEvaluation::evaluate_clause`].
#[implements("FR-049-AC-7")]
pub fn evaluate_clause_with_session_limits(
    package: &CheckedPackage,
    clause: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    session: SessionLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<ClauseEvaluation, CallFailure> {
    evaluate_source_clause_with_observation(package, clause, observations, None, session, ctx, None)
}

impl CheckedPackageEvaluation for CheckedPackage {
    #[implements("FR-531-AC-76")]
    fn evaluate_aggregate_component(
        &self,
        key: &NodeKey,
        slot: &filament_contract_model::CheckedUseLocationSlot,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        context: Option<&filament_semantic_value::provenance::OccurrenceKey>,
    ) -> Result<Option<Evaluation>, TemporalUseFailure> {
        let clause = match context {
            Some(claim) => source_clause_for_use(self.checked(), key, claim)?,
            None => source_clause(self.checked(), key)?,
        };
        use filament_contract_model::CheckedUseLocationSlot as Slot;
        let ordinal = match slot {
            Slot::AggregateThreshold { formula_ordinal }
            | Slot::AggregateValue { formula_ordinal }
            | Slot::AggregateFilter { formula_ordinal }
            | Slot::AggregatePredicate { formula_ordinal } => *formula_ordinal,
            _ => {
                return Err(CallFailure::Fault(InternalFault::new(
                    "FR-940",
                    "aggregate-component-selected",
                ))
                .into())
            }
        };
        let position = usize::try_from(ordinal).map_err(|_| {
            CallFailure::Fault(InternalFault::new("FR-940", "aggregate-position-fits"))
        })?;
        let expressions = clause
            .aggregates()
            .get(&position)
            .map(|conditions| conditions.read())
            .ok_or_else(|| {
                CallFailure::Fault(InternalFault::new(
                    "FR-940",
                    "aggregate-conditions-retained",
                ))
            })?;
        let expression = match slot {
            Slot::AggregateThreshold { .. } => Some(expressions.threshold),
            Slot::AggregateValue { .. } => expressions.value,
            Slot::AggregateFilter { .. } => expressions.filter,
            Slot::AggregatePredicate { .. } => expressions.predicate,
            _ => None,
        };
        let Some(expression) = expression else {
            if matches!(slot, Slot::AggregateFilter { .. }) {
                return Ok(None);
            }
            return Err(CallFailure::Fault(InternalFault::new(
                "FR-940",
                "aggregate-expression-present",
            ))
            .into());
        };
        evaluate_checked_state_predicate(
            self,
            Some(expression.0),
            expression.1,
            objects,
            holds_bindings(clause, over, captures, ctx),
            None,
            ctx,
        )
        .map(Some)
        .map_err(|fault| CallFailure::Fault(fault).into())
    }
    fn call(
        &self,
        function: &QualifiedName,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        let mut run = SuppliedRun::new(
            SuppliedLimits::default(),
            ctx.bounds().clone(),
            ctx.builder().clone(),
        )
        .map_err(CallFailure::Supplied)?;
        self.call_supplied(function, arguments, objects, ctx, &mut run)
    }

    fn call_observing_applications(
        &self,
        function: &QualifiedName,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        options: ApplicationObservationOptions,
    ) -> ApplicationObservation {
        let mut observed = Vec::new();
        let mut unavailable_imported_call = false;
        let mut function_evaluations = 0;
        let mut function_case_limit_reached = false;
        let evaluation = (|| {
            let name = function
                .as_unqualified()
                .ok_or_else(|| InputRefusal::UnknownFunction(function.render_double_colon()))?;
            let callable = self
                .checked()
                .functions()
                .callable(name)
                .ok_or_else(|| InputRefusal::UnknownFunction(function.render_double_colon()))?;
            let state = self
                .checked()
                .functions()
                .function_by_identity(callable.identity())
                .ok_or_else(|| {
                    CallFailure::Fault(InternalFault::new("S6a", "evaluation-callable-unresolved"))
                })?;
            let mut run = SuppliedRun::new(
                SuppliedLimits::default(),
                ctx.bounds().clone(),
                ctx.builder().clone(),
            )
            .map_err(CallFailure::Supplied)?;
            admit_arguments(
                callable.parameters(),
                &arguments,
                objects,
                self.checked().scope().types(),
                &mut run,
                ctx.bounds(),
                ctx.builder(),
            )?;
            if options.function_case_limit == 0 {
                function_case_limit_reached = true;
                let stop = Stop::ValueLimit {
                    limit: filament_exact::LimitKind::LiveOccurrences,
                    bound: 0,
                    needed: filament_exact::Needed::Exact(1),
                };
                return Ok(Evaluation {
                    outcome: FamilyOutcome::Evaluated(Outcome::Stopped(stop.clone())),
                    location: Some(state.body().location().clone()),
                    losses: Vec::new(),
                    stop: Some(Box::new(ctx.stop_record(Some(&stop), None))),
                    peak_live_occurrences: 0,
                });
            }
            function_evaluations = 1;
            Ok(Machine::observing_applications(
                self.checked().scope(),
                self.checked(),
                Some(self.clock_declaration_table()),
                objects,
                ctx,
                self.checked().dispatch_tables(),
                ApplicationObserver {
                    observed: &mut observed,
                    unavailable_imported_call: &mut unavailable_imported_call,
                    function_case_limit: options.function_case_limit,
                    function_evaluations: &mut function_evaluations,
                    function_case_limit_reached: &mut function_case_limit_reached,
                },
            )
            .run(state.body(), state.slots(), arguments)?)
        })();
        ApplicationObservation {
            evaluation,
            observed,
            unavailable_imported_call,
            function_evaluations,
            function_case_limit_reached,
        }
    }

    fn call_supplied(
        &self,
        function: &QualifiedName,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        run: &mut SuppliedRun,
    ) -> Result<Evaluation, CallFailure> {
        let session = ctx.session_limits();
        call_checked_package_with_session_limits(
            self, function, arguments, objects, ctx, run, session,
        )
    }

    fn evaluate(
        &self,
        expression: &ExpressionRecord,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        self.evaluate_with_session_limits(expression, arguments, objects, ctx.session_limits(), ctx)
    }

    #[implements("FR-279-AC-6", "FR-403-AC-13")]
    fn evaluate_with_session_limits(
        &self,
        expression: &ExpressionRecord,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        session: SessionLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        evaluate_expression(
            self,
            expression,
            arguments,
            objects,
            session,
            ctx,
            Entry {
                admit_environment: true,
                reject_pre_outside_value_family: false,
            },
        )
    }

    #[implements("FR-279-AC-6", "FR-403-AC-13")]
    fn evaluate_execute_expression_with_session_limits(
        &self,
        expression: &ExpressionRecord,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        session: SessionLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        evaluate_expression(
            self,
            expression,
            arguments,
            objects,
            session,
            ctx,
            Entry {
                admit_environment: true,
                reject_pre_outside_value_family: true,
            },
        )
    }

    fn evaluate_protocol_slot(
        &self,
        slot: &ProtocolSlot,
        supply: &ProtocolSupply<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ProtocolSlotEvaluation, CallFailure> {
        let admitting = match supply.observation {
            Some(filament_semantic_value::admission::ObservationAdmission::Admitted(
                observation,
            )) if observation.is_for_package(self) => observation.evaluation_view(),
            _ => None,
        };
        let view =
            admitting.unwrap_or_else(|| fsl_package_read::evaluation_view::evaluation_view(self));
        let descriptor = fsl_package_read::ProtocolSlotDescriptor::new(
            slot.node.clone(),
            slot.member.clone(),
            slot.index,
        );
        let selected = view
            .select_protocol_slot(
                &descriptor,
                &bare::slot_read_bounds(ctx.bounds()),
                ctx.builder(),
            )
            .map_err(protocol_slot::resolve::selection_failure)?;
        self.evaluate_selected_protocol_slot(&view, &selected, supply, ctx)
    }

    fn evaluate_selected_protocol_slot(
        &self,
        view: &fsl_package_read::evaluation_view::AdmittedEvaluationView<'_>,
        selected: &fsl_package_read::evaluation_view::SelectedProtocolTerm<'_, '_>,
        supply: &ProtocolSupply<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ProtocolSlotEvaluation, CallFailure> {
        if !view.is_for_package(self) || !view.is_same_view(selected.root().view()) {
            return Err(protocol_slot::resolve::refused(
                "invalid_model_binding",
                "wrong-model-selection",
                CallAdmissionLocus::Node(selected.root().node().clone()),
            ));
        }
        let sources = selected
            .sources()
            .iter()
            .map(|source| SourceView {
                index: source.index(),
                value_type: source.value_type(),
                binder: source.binder(),
            })
            .collect::<Vec<_>>();
        let admission_bounds = bare::slot_read_bounds(ctx.bounds());
        let slot_supply::AdmittedSupply {
            mut frame,
            reference_origins,
            unavailable,
            binder_slots: _,
        } = slot_supply::admit_slot_supply(
            &slot_supply::CheckedHost {
                package: self,
                selected,
                bounds: &admission_bounds,
                storage: ctx.builder(),
            },
            &sources,
            selected.frame_len(),
            supply,
        )?;
        let empty = ObjectEnvironment::default();
        let current = supply
            .observation
            .and_then(|admission| admission.authority().ok())
            .map(|observation| observation.environment())
            .unwrap_or(&empty);
        let no_reads = std::collections::BTreeMap::new();
        // One machine over either node source: the checked body, or the
        // reader's projection of the same slot.
        macro_rules! machine {
            () => {
                Machine::with_pre(
                    self.checked().scope(),
                    self.checked(),
                    Some(self.clock_declaration_table()),
                    current,
                    PreObservation {
                        pre_objects: None,
                        reads: Some(&no_reads),
                    },
                    ctx,
                    self.checked().dispatch_tables(),
                )
                .with_reference_origins(reference_origins)
            };
        }
        // FR-390-AC-16: a reader-backed view evaluates every slot root, of
        // whatever kind, through its admitted projection on the one machine.
        let run: Result<_, CallFailure> =
            match selected.reader_slot() {
                None => {
                    let body = selected.checked_body();
                    frame.resize_with(body.frame_slots(frame.len()), || None);
                    machine!()
                        .run_protocol_frame(body.root(), frame, unavailable)
                        .map_err(CallFailure::Fault)
                }
                Some(fsl_package_read::reader_protocol_projection::ReaderSlot::Projected(
                    projection,
                )) => {
                    if selected.sources().iter().any(|source| {
                        projection.local_slot(source.binder()) != Some(source.index())
                    }) {
                        Err(CallFailure::Fault(InternalFault::new(
                            "FR-390",
                            "reader-slot-binder-is-the-selected-frame-slot",
                        )))
                    } else {
                        frame.resize_with(projection.frame_slots().max(frame.len()), || None);
                        let root = evaluate::reader_source::ReaderNode::root(projection);
                        machine!()
                            .run_protocol_frame(root, frame, unavailable)
                            .map_err(CallFailure::Fault)
                    }
                }
                Some(fsl_package_read::reader_protocol_projection::ReaderSlot::Unsupported(
                    unsupported,
                )) => Err(unsupported_projection(unsupported)),
                Some(fsl_package_read::reader_protocol_projection::ReaderSlot::Fault(fault)) => {
                    Err(CallFailure::Fault(fault.clone()))
                }
            };
        match run? {
            Ok(evaluation) => Ok(ProtocolSlotEvaluation::Evaluated(evaluation)),
            Err((binder, cause, location, _)) => Ok(ProtocolSlotEvaluation::Unavailable {
                binder,
                cause,
                location,
            }),
        }
    }

    fn evaluate_holds(
        &self,
        atom: &HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        let (clause, condition, slots) = source_condition(self.checked(), atom)?;
        let bindings = holds_bindings(clause, over, captures, ctx);
        let (machine, bindings) = Machine::new(
            self.checked().scope(),
            self.checked(),
            Some(self.clock_declaration_table()),
            objects,
            ctx,
            self.checked().dispatch_tables(),
        )
        .with_entry(bindings);
        machine
            .run(condition, slots, bindings)
            .map_err(CallFailure::Fault)
    }

    #[allow(clippy::too_many_arguments)] // each value is an explicit evaluation input
    fn evaluate_model_holds(
        &self,
        atom: &HoldsAtom,
        over: Value,
        absent_population: Option<&PopulationKey>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        let (clause, condition, slots) = source_condition(self.checked(), atom)?;
        let reads = std::collections::BTreeMap::new();
        let absent = match absent_population {
            Some(population) => {
                let Value::Reference(key) = &over else {
                    return Err(CallFailure::Fault(InternalFault::new(
                        "FR-125",
                        "absent-model-over-is-reference",
                    )));
                };
                Some((population, key.clone()))
            }
            None => None,
        };
        let bindings = holds_bindings(clause, over, captures, ctx);
        let mut machine = Machine::with_pre(
            self.checked().scope(),
            self.checked(),
            Some(self.clock_declaration_table()),
            objects,
            PreObservation {
                pre_objects: None,
                reads: Some(&reads),
            },
            ctx,
            self.checked().dispatch_tables(),
        )
        .with_reference_bindings(reference_bindings);
        if let Some((population, key)) = absent {
            machine = machine.with_absent_key(0, population.as_str().to_owned(), key.clone());
            if clause.clause().trigger().is_some() {
                machine = machine.with_absent_key(1, population.as_str().to_owned(), key);
            }
        }
        let (machine, bindings) = machine.with_entry(bindings);
        machine
            .run(condition, slots, bindings)
            .map_err(CallFailure::Fault)
    }

    fn evaluate_holds_traced(
        &self,
        atom: &HoldsAtom,
        binders: HoldsBinders<'_>,
        objects: &ObjectEnvironment,
        observation: ObservationIdentity,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseEvaluation, CallFailure> {
        let HoldsBinders { over, captures } = binders;
        let (clause, condition, slots) = source_condition(self.checked(), atom)?;
        // `over` is slot 0 and the condition's receiver: a value read from
        // it is rooted at its declared object identity (FR-107 "The
        // receiver path").
        let subject = s6a::separation::ValuePathSubject::Object(over.clone());
        let mut trail = s6a::separation::Trail::new(observation.clone(), None);
        trail.receiver = Some(over.clone());
        trail.bindings.push(Some(subject.clone()));
        let bindings = holds_bindings(clause, Value::Reference(over.clone()), captures, ctx);
        let (machine, bindings) = Machine::new(
            self.checked().scope(),
            self.checked(),
            Some(self.clock_declaration_table()),
            objects,
            ctx,
            self.checked().dispatch_tables(),
        )
        .with_trail(trail)
        .with_entry(bindings);
        let (evaluation, trail) = machine
            .run_traced(condition, slots, bindings)
            .map_err(CallFailure::Fault)?;
        Ok(ClauseEvaluation::new(
            evaluation,
            trail,
            Some(RuntimeValuePath {
                observation,
                subject,
                steps: Vec::new(),
            }),
        ))
    }

    fn evaluate_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        let (guard, slots) = source_clause(self.checked(), clause)?
            .guard()
            .ok_or_else(|| {
                CallFailure::Fault(InternalFault::new("S6a", "guard-resolved-by-clause"))
            })?;
        let bindings = guard_bindings(over, ctx);
        let (machine, bindings) = Machine::new(
            self.checked().scope(),
            self.checked(),
            Some(self.clock_declaration_table()),
            objects,
            ctx,
            self.checked().dispatch_tables(),
        )
        .with_entry(bindings);
        machine
            .run(guard.root(), slots, bindings)
            .map_err(CallFailure::Fault)
    }

    fn evaluate_model_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&PopulationKey>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        let (guard, slots) = source_clause(self.checked(), clause)?
            .guard()
            .ok_or_else(|| {
                CallFailure::Fault(InternalFault::new("S6a", "guard-resolved-by-clause"))
            })?;
        let reads = std::collections::BTreeMap::new();
        let absent = match absent_population {
            Some(population) => {
                let Value::Reference(key) = &over else {
                    return Err(CallFailure::Fault(InternalFault::new(
                        "FR-125",
                        "absent-model-over-is-reference",
                    )));
                };
                Some((population, key.clone()))
            }
            None => None,
        };
        let bindings = guard_bindings(over, ctx);
        let mut machine = Machine::with_pre(
            self.checked().scope(),
            self.checked(),
            Some(self.clock_declaration_table()),
            objects,
            PreObservation {
                pre_objects: None,
                reads: Some(&reads),
            },
            ctx,
            self.checked().dispatch_tables(),
        )
        .with_reference_bindings(reference_bindings);
        if let Some((population, key)) = absent {
            for slot in [0, 1] {
                machine =
                    machine.with_absent_key(slot, population.as_str().to_owned(), key.clone());
            }
        }
        let (machine, bindings) = machine.with_entry(bindings);
        machine
            .run(guard.root(), slots, bindings)
            .map_err(CallFailure::Fault)
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_holds_for_use(
        &self,
        atom: &HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, TemporalUseFailure> {
        evaluate_holds_at_claim(self, atom, over, captures, objects, ctx, claim)
            .map_err(TemporalUseFailure::Call)
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_holds_for_use(
        &self,
        atom: &HoldsAtom,
        over: Value,
        absent_population: Option<&PopulationKey>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, TemporalUseFailure> {
        evaluate_model_holds_at_claim(
            self,
            atom,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            ctx,
            claim,
        )
        .map_err(TemporalUseFailure::Call)
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_holds_traced_for_use(
        &self,
        atom: &HoldsAtom,
        binders: HoldsBinders<'_>,
        objects: &ObjectEnvironment,
        observation: ObservationIdentity,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<ClauseEvaluation, TemporalUseFailure> {
        evaluate_holds_traced_at_claim(self, atom, binders, objects, observation, ctx, claim)
            .map_err(TemporalUseFailure::Call)
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, TemporalUseFailure> {
        evaluate_guard_at_claim(self, clause, over, objects, ctx, claim)
            .map_err(TemporalUseFailure::Call)
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&PopulationKey>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        ctx: &mut EvalContext<'_>,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Evaluation, TemporalUseFailure> {
        evaluate_model_guard_at_claim(
            self,
            clause,
            over,
            absent_population,
            objects,
            reference_bindings,
            ctx,
            claim,
        )
        .map_err(TemporalUseFailure::Call)
    }

    fn evaluate_hyper_holds(
        &self,
        clause: &filament_checked::model::hyper::CheckedHyperClause,
        atom: filament_checked::model::temporal::FormulaNodeId,
        slots: Vec<crate::hyper::HyperSlot>,
        components: &[&ObjectEnvironment],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        evaluate_hyper_holds_inner(self, clause, atom, slots, components, None, ctx)
    }

    fn evaluate_step_predicate(
        &self,
        clause: &filament_checked::model::hyper::CheckedHyperClause,
        part: crate::hyper::MatchPart,
        conjunct: usize,
        labels: &[crate::hyper::StepLabel<'_>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, CallFailure> {
        use crate::hyper::MatchPart;
        let fault = |invariant| CallFailure::Fault(InternalFault::new("S6a", invariant));
        let (conjuncts, expected) = match part {
            MatchPart::Universal => (
                clause.mu_universal(),
                clause
                    .quantifiers()
                    .iter()
                    .filter(|quantifier| {
                        quantifier.kind() == filament_checked::model::hyper::QuantifierKind::Forall
                    })
                    .count(),
            ),
            MatchPart::Existential => (clause.mu_existential(), clause.quantifiers().len()),
        };
        let predicate = conjuncts
            .get(conjunct)
            .ok_or_else(|| fault("step-predicate-conjunct-in-range"))?;
        if labels.len() != expected {
            return Err(fault("step-predicate-reads-one-label-per-trace"));
        }
        let mut values = Vec::with_capacity(predicate.slots().len());
        for read in predicate.slots() {
            let trace = match read {
                StepRead::Operation { trace } | StepRead::Receiver { trace, .. } => trace,
                StepRead::Argument(argument) => argument.trace(),
                StepRead::Stutter => return Err(fault("step-predicate-slot-is-a-read")),
            };
            let label = clause
                .quantifiers()
                .iter()
                .position(|quantifier| quantifier.variable() == trace)
                .and_then(|index| labels.get(index))
                .ok_or_else(|| fault("step-predicate-label-of-a-trace"))?;
            match crate::hyper::slot_value(read, label, ctx) {
                Ok(value) => values.push(value),
                Err(crate::hyper::SlotFailure::Stopped(stop)) => {
                    return Err(bare::call_stop(values.len(), stop));
                }
                Err(crate::hyper::SlotFailure::Undecodable) => {
                    return Err(fault("step-label-decodes-at-its-type"));
                }
            }
        }
        let (condition, count) = predicate.condition();
        let no_objects: Vec<(filament_exact::ObjectReference, Vec<(&str, FieldValue)>)> =
            Vec::new();
        // A stop building the empty closure is held and reported at the
        // condition's root; the run then reads no object.
        let (objects, values) = match filament_semantic_value::object_closure::ObjectClosure::new(
            self.checked().scope().types(),
            no_objects,
            &[],
            ctx.bounds(),
            ctx.builder(),
        ) {
            Ok(closure) => (ObjectEnvironment::new(closure), Ok(values)),
            Err(filament_semantic_value::object_closure::ObjectClosureError::Stopped(stop)) => {
                (ObjectEnvironment::default(), Err(stop))
            }
            Err(_) => return Err(fault("empty-object-closure-admits")),
        };
        let (machine, values) = Machine::new(
            self.checked().scope(),
            self.checked(),
            Some(self.clock_declaration_table()),
            &objects,
            ctx,
            self.checked().dispatch_tables(),
        )
        .with_entry(values);
        machine
            .run(condition.root(), count, values)
            .map_err(CallFailure::Fault)
    }

    #[implements("FR-107-AC-21", "FR-107-AC-22", "FR-107-AC-23")]
    #[implements("FR-1040-AC-13", "FR-262-AC-14")]
    fn evaluate_clause_with_observation(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        ctx: &mut EvalContext<'_>,
        limits: Option<ConsequentObservationLimits>,
    ) -> Result<ClauseEvaluation, CallFailure> {
        evaluate_source_clause_with_observation(
            self,
            clause,
            observations,
            None,
            ctx.session_limits(),
            ctx,
            limits,
        )
    }

    fn evaluate_clause_set(
        &self,
        clauses: &[(
            QualifiedName,
            &fsl_semantics::model::observation::AdmittedObservations,
        )],
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseSetEvaluation, CallFailure> {
        clause_set::evaluate_clause_set(self, clauses, self.checked().scope().types(), ctx)
    }

    #[implements("FR-366-AC-4", "FSpec-FR-331-AC-87")]
    fn evaluate_value_invariants(
        &self,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        ctx: &mut EvalContext<'_>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
        value_invariants::evaluate(self, observations, ctx, owner)
    }

    #[implements("FSpec-FR-331-AC-87")]
    fn evaluate_current_value_invariants(
        &self,
        current: &fsl_semantics::model::observation::Observation,
        ctx: &mut EvalContext<'_>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
        value_invariants::evaluate_current(self, current, ctx, owner)
    }

    #[implements("FSpec-FR-331-AC-87")]
    fn evaluate_value_invariant_selection(
        &self,
        observations: &fsl_semantics::model::observation::ValueInvariantObservations,
        ctx: &mut EvalContext<'_>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ValueInvariantEvaluation, ValueInvariantEvaluationFailure> {
        value_invariants::evaluate_selection(self, observations, ctx, owner)
    }

    fn check_separation(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        claim: WitnessClaim<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Separation, CallFailure> {
        let setup = ClauseSetup::of(self, clause, observations, ctx)?;
        let graph = self.checked();
        let declaration = setup.declaration;
        let Some((lets, quantifier)) = resolve_quantifier(graph, declaration, claim.quantifier)
        else {
            return Ok(Separation::Unmet(SeparationStep::Quantifier));
        };
        let reads: std::collections::BTreeMap<
            filament_semantic_value::location::ExpressionLocation,
            filament_checked::model::observation::Observation,
        > = declaration
            .reads()
            .map(|(location, observation)| (location.clone(), observation))
            .collect();
        let evaluator_lets = lets;
        Machine::with_pre(
            graph.scope(),
            graph,
            Some(self.clock_declaration_table()),
            setup.current,
            PreObservation {
                pre_objects: setup.pre,
                reads: Some(&reads),
            },
            ctx,
            graph.dispatch_tables(),
        )
        .with_trail(setup.trail)
        .with_reference_origins(setup.reference_origins)
        .separate(
            declaration.slots(),
            setup.bindings,
            &evaluator_lets,
            quantifier,
            claim,
        )
        .map_err(CallFailure::Fault)
    }

    fn evaluate_collection_write(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        field: &str,
        written: &filament_checked::model::timed::CheckedClockWritten,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<collection_write::WrittenCollection>, CallFailure> {
        let setup = ClauseSetup::of(self, clause, observations, ctx)?;
        collection_write::evaluate(self, &setup, field, written, ctx)
    }

    fn evaluate_frame(
        &self,
        frame: NodeKey,
        invocation: &fsl_semantics::model::observation::AdmittedInvocation<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<FrameEvaluation, CallFailure> {
        if invocation.frame != frame {
            return Err(InputRefusal::ObservationsMismatch.into());
        }
        let mut env = s6a::protocol_clause::ProtocolClauseEnv::frame(self, invocation);
        let evaluation = evaluate_declaration(
            S6aFamilyKind::ProtocolClause,
            &frame,
            EvaluationTarget::ProtocolClause(&mut env),
            ctx,
        )
        .map_err(CallFailure::Fault)?;
        Ok(FrameEvaluation {
            evaluation,
            witness: env.witness.take(),
        })
    }
}

/// FR-120 "Directly solved assignments", FR-851: the targets of the
/// postcondition `clause` of `package` over `observations`, each `e`
/// evaluated under `ctx`.
///
/// # Errors
///
/// Refuses as [`CheckedPackageEvaluation::evaluate_clause`] does for an
/// unknown clause or mismatched observations; a fault of an evaluation.
///
pub(crate) fn source_post_targets(
    package: &CheckedPackage,
    clause: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    admitted: &dyn Fn(&post_targets::PostField) -> bool,
    row_read: Option<(&TypeEnvironment, &RowFieldRead<'_>)>,
    ctx: &mut EvalContext<'_>,
) -> Result<post_targets::PostTargets, CallFailure> {
    let setup = ClauseSetup::of(package, clause, observations, ctx)?;
    let graph = package.checked();
    let reads: std::collections::BTreeMap<_, _> = setup
        .declaration
        .reads()
        .map(|(location, observation)| (location.clone(), observation))
        .collect();
    let mut frame: Vec<Option<Value>> = setup.bindings.into_iter().map(Some).collect();
    frame.resize_with(setup.declaration.slots().max(frame.len()), || None);
    let evaluator_body = setup.declaration.body();
    post_targets::targets(
        evaluator_body.root(),
        setup.declaration.binds_result(),
        &frame,
        admitted,
        |node| {
            let frame = bare::copy_frame(&*ctx, &frame)?;
            Machine::with_world(
                evaluate::World::Checked {
                    scope: graph.scope(),
                    graph,
                    types: row_read.map(|(types, _)| types),
                },
                setup.current,
                setup.pre,
                Some(&reads),
                &mut *ctx,
                graph.dispatch_tables(),
            )
            .with_clock_declarations(package.clock_declaration_table().clone())
            .with_row_field(row_read.map(|(_, read)| read))
            .with_reference_origins(setup.reference_origins.clone())
            .run_frame(node, frame)
            .map(|evaluation| evaluation.outcome)
            .map_err(CallFailure::Fault)
        },
    )
}

#[cfg(test)]
mod native_allocation_tests;

#[cfg(test)]
mod union_admission;

#[cfg(test)]
mod quantifier_stop_tests;

#[cfg(test)]
include!("expression_tests.rs");

pub use evaluate::plan_nodes;

mod plan_terms;
pub use plan_terms::PlanTerms;
