// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete-V1 value expressions and total pure functions (FR-145, FR-146).
//!
//! [`fsl_semantics::PackageDeclarations::check`] resolves names, types every
//! body and measure, checks every definedness obligation on a reachable
//! path and the `decreases` obligations of every recursive component, all
//! before any charge -- that checking-stage logic lives in the layer-3
//! [`fsl_semantics::check`] module (ADR-011 §7.3 M-5, FR-068). This module
//! is what remains at layer 5 (S6a): [`CheckedPackage::call`] and
//! [`CheckedPackage::evaluate`] run already-checked code under a
//! [`Meter`], reaching `check`'s checked-output state only
//! through its public accessors, never through a private field (US-009).

use filament_checked::node::{NodeKind, Visit};
mod application_observation;
pub use application_observation::{
    ApplicationObservation, ApplicationObservationOptions, OperationCharge, OperationLedger,
    TruncatedOperationLedger,
};
use application_observation::{ApplicationObserver, OperationCapture};
mod bare;
pub(crate) use bare::evaluate_hyper_holds_with_component_bindings as evaluate_bare_hyper_holds_with_component_bindings;
pub(crate) use bare::evaluate_state_clause_with_types;
pub(crate) use bare::{
    evaluate_model_capture as evaluate_bare_model_capture, evaluate_model_holds_for_use_with_types,
    evaluate_model_holds_with_types, evaluate_model_relation_tuple,
};
pub(crate) use evaluate::reader_source::package_node_reads_diagnostic;
pub(crate) use evaluate::reader_source::package_operation_footprint_diagnostic;
pub(crate) use evaluate::reader_source::package_operation_footprint_diagnostic_selecting;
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
    evaluate_with_meter_factory as evaluate_clause_set_using, ClauseHost,
    Verdict as ClauseSetVerdict,
};

mod closure;
pub mod collection_write;
mod diagnostic;
pub use diagnostic::PreparedDiagnosticPoints;
pub(crate) use diagnostic::PreparedDiagnosticSelection;
mod evaluate;
mod family;
#[cfg(test)]
mod native_frame_tests;
pub mod post_targets;
mod protocol_slot;
mod s6a;
mod slot_admission;
mod slot_supply;
pub use slot_admission::object_environment_refusal;
use slot_supply::SourceView;
mod value_invariants;

pub(crate) use bare::evaluate_generated_package_protocol_frame_diagnostic;
pub(crate) use bare::evaluate_generated_package_protocol_proof;
pub(crate) use bare::evaluate_generated_package_protocol_slot;
pub(crate) use bare::evaluate_generated_package_protocol_slot_diagnostic;
pub(crate) use bare::evaluate_owned_package_protocol_frame_diagnostic;
pub(crate) use bare::evaluate_owned_package_protocol_frame_with_points_diagnostic;
pub(crate) use bare::evaluate_prepared_package_state_clause_frame_diagnostic;
pub(crate) use bare::evaluate_prepared_package_state_clause_frame_with_points_diagnostic;
pub use bare::evaluate_selected_protocol_slot as bare_evaluate_selected_protocol_slot;
pub(crate) use bare::native_frame_key_work;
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
    evaluate_terminal_predicate as evaluate_bare_terminal_predicate, StateGraphOver,
};
pub(crate) use evaluate::reader_source::{
    package_constraint_reads, package_guard_reads, package_node_reads, package_operation_footprint,
    package_slot_reads, package_term_reads, ProjectedClause,
};
use evaluate::{Machine, ReferenceOrigins};
use filament_checked::model::hyper::StepRead;
use filament_eval::{Registry, SessionLimits};
use filament_exact::{FieldValue, Meter, NodeKey, Outcome, Value, ValueType};
use filament_semantic_value::admission::AdmissionRecord;
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::supplied_stop::{
    SuppliedCause, SuppliedFailure, SuppliedLimits, SuppliedPhase, SuppliedRun, SuppliedStop,
};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::SelfKind;
use ix_trace_rs::implements;
use s6a::{ReferenceEvaluation, S6aFamilyKind};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

pub(crate) use clause_set::evaluate_with_meter_factory as evaluate_clause_set;
mod consequent;
pub use clause_set::{ClauseSetEntry, ClauseSetEvaluation, ClauseSetOutcome};
pub use closure::{PackageClosure, PackageTask};
pub use consequent::{
    ConsequentContext, ConsequentContextKind, ConsequentContextRef, ConsequentObservation,
    ConsequentObservationLimits, ConsequentObservationRefusal, ConsequentState, ObservedConsequent,
};
pub(crate) use evaluate::native_protocol_session_policy;
pub use evaluate::{convert_text_value, refusal_record};
pub use family::{InvalidQualifiedName, QualifiedName};
pub use protocol_slot::{
    BinderCharges, ChargeAmounts, ProtocolReferenceOccurrence, ProtocolSlot,
    ProtocolSlotEvaluation, ProtocolSuppliedValue, ProtocolSupply, SuppliedValue,
    BINDER_ACCOUNTING_VERSION,
};
pub use s6a::separation::{
    ClauseEvaluation, ClauseRead, ComparisonReport, InvocationBinding, ObservationIdentity,
    RuntimeValuePath, Separation, SeparationStep, StopReport, ValuePathStep, ValuePathSubject,
    WitnessClaim,
};
pub use value_invariants::{ValueInvariantEvaluation, ValueInvariantOutcome, ValueInvariantResult};

// `CheckedExpression` is `check`'s own checked-output type; this module
// imports it from `fsl_semantics::check` and re-exports none of it (FR-068-AC-10 is
// retired: ADR-011 §7.2 forbids a root re-export of an item that
// moves to `fsl-semantics`). `CheckedPackage` (S4 in-process) is layer 4's
// own canonical type, imported from `fsl-package` and re-exported by none of
// this crate (FR-087-AC-9 as amended): callers name it at
// `fsl_package::CheckedPackage` and bring `CheckedPackageEvaluation` into
// scope to call it.
use filament_eval::{
    CallAdmissionFailure, CallAdmissionLocus, CallFailure, Evaluation, FamilyOutcome,
};
use filament_semantic_value::catalog::CatalogCode;
use fsl_package::CheckedPackage;
use fsl_semantics::source::CheckedModelRelation;
use fsl_semantics::{CheckedExpression, CheckedNode};

fn protocol_reference_failure(
    authority: &fsl_package::AdmittedProtocolObservation<'_>,
    binder: NodeKey,
    failure: fsl_semantics::model::observation::AdmissionFailure,
) -> CallFailure {
    let (record, incomplete) = match failure {
        fsl_semantics::model::observation::AdmissionFailure::Refused(record) => (*record, false),
        fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => (*record, true),
        fsl_semantics::model::observation::AdmissionFailure::Fault(fault) => {
            return CallFailure::Fault(fault);
        }
    };
    let locus = match record.fields.get("population") {
        Some(population) if matches!(record.catalog.code(), "incomplete_population") => {
            match authority.environment().population_node(population) {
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
                fields: std::collections::BTreeMap::from([("what", what.to_owned())]),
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
/// `unsupported-feature` at its node, before evaluation and with no charge.
fn unsupported_projection(unsupported: &fsl_package::UnsupportedView) -> CallFailure {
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
    node: fsl_semantics::CheckedNode<'_>,
    slots: usize,
    arguments: Vec<Value>,
    formed_units: &fsl_semantics::FormedUnits,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let evaluator_node = node.evaluator_node();
    let evaluator_formed_units = formed_units.evaluator_view();
    let objects = ObjectEnvironment::default();
    Machine::new(
        package.graph().evaluator_scope(),
        package.graph(),
        &objects,
        meter,
        package.graph().evaluator_dispatch_tables(),
    )
    .with_formed_units(&evaluator_formed_units)
    .run(evaluator_node, slots, arguments)
}

/// FR-187 (ADR-024 PM-5): evaluate the reward `reward` of `package` on
/// `arguments`, one value per parameter of its operation in declared order.
/// A reward reads its operation's parameters alone, so the object
/// environment is empty.
pub fn evaluate_reward(
    package: &CheckedPackage,
    reward: &fsl_semantics::source::Reward,
    arguments: Vec<Value>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    evaluate_reward_in_graph(package.graph(), reward, arguments, meter)
}

/// Evaluate an S3 reward against its assembled checked graph (FR-185). This
/// is the graph-level half of `evaluate_reward`; it lets S3 call the same
/// S6a interpreter before S4 has built a `CheckedPackage`.
pub fn evaluate_reward_in_graph(
    graph: &fsl_semantics::CheckedGraph,
    reward: &fsl_semantics::source::Reward,
    arguments: Vec<Value>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let objects = ObjectEnvironment::default();
    Machine::new(
        graph.evaluator_scope(),
        graph,
        &objects,
        meter,
        graph.evaluator_dispatch_tables(),
    )
    .run(
        reward.expression().evaluator_node(),
        reward.slots(),
        arguments,
    )
}

/// The S6a reward evaluator supplied to every S3 check by the spine.
#[derive(Clone, Copy, Debug, Default)]
pub struct S6aRewardEvaluator;

#[implements("FR-090-AC-27")]
fn reward_incomplete_failure(
    cause: &dyn filament_semantic_value::incomplete::IncompleteCoded,
    meter: &mut Meter,
) -> fsl_semantics::RewardEvaluationFailure {
    let catalog = cause.catalog_code();
    let mut failure = fsl_semantics::RewardEvaluationFailure {
        diagnostic_code: fsl_foundation::diagnostic::Code::StageLimitExceeded,
        catalog,
        fields: Vec::new(),
        semantic_incomplete: None,
        meter_incomplete: None,
    };
    match crate::semantic_incomplete::snapshot(cause, meter) {
        Ok(snapshot) => failure.semantic_incomplete = Some(Box::new(snapshot)),
        Err(crate::semantic_incomplete::SnapshotFailure::Incomplete(incomplete)) => {
            failure.meter_incomplete = Some(Box::new(incomplete));
        }
        Err(crate::semantic_incomplete::SnapshotFailure::Allocation { requested }) => {
            failure.fields.push(("requested", requested.to_string()));
        }
    }
    failure
}

impl fsl_semantics::RewardEvaluator for S6aRewardEvaluator {
    #[implements("FR-090-AC-27")]
    fn evaluate(
        &self,
        graph: &fsl_semantics::CheckedGraph,
        reward: &fsl_semantics::source::Reward,
        arguments: Vec<Value>,
        meter: &mut Meter,
    ) -> Result<Value, fsl_semantics::RewardEvaluationFailure> {
        use filament_eval::{FamilyOutcome, FamilyResult};
        use filament_semantic_value::catalog::CatalogCode;
        use fsl_foundation::diagnostic::{kernel_refusal_record, refusal_record, Code};

        fn failure(
            diagnostic_code: Code,
            catalog: CatalogCode,
            fields: impl IntoIterator<Item = (&'static str, String)>,
        ) -> fsl_semantics::RewardEvaluationFailure {
            fsl_semantics::RewardEvaluationFailure {
                diagnostic_code,
                catalog,
                fields: fields.into_iter().collect(),
                semantic_incomplete: None,
                meter_incomplete: None,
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

        let evaluation =
            evaluate_reward_in_graph(graph, reward, arguments, meter).map_err(|_| {
                failure(
                    Code::RuntimeInvariant,
                    CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                    std::iter::empty::<(&'static str, String)>(),
                )
            })?;
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(value)) => Ok(value),
            FamilyOutcome::Evaluated(Outcome::Undefined(reason)) => Err(failure(
                Code::UndefinedExpression,
                CatalogCode::new("undefined_expression", "unproved-nonzero"),
                [("reason", format!("{reason:?}"))],
            )),
            FamilyOutcome::Evaluated(Outcome::Refused(refusal)) => {
                let Some(record) = kernel_refusal_record(&refusal, None) else {
                    return Err(failure(
                        Code::RuntimeInvariant,
                        CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                        [("reason", format!("{refusal:?}"))],
                    ));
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
            FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)) => Err(failure(
                Code::StageLimitExceeded,
                CatalogCode::new("stage_limit_exceeded", "work-budget-exceeded"),
                [
                    ("limit", incomplete.limit.to_string()),
                    ("consumed", incomplete.consumed.to_string()),
                    ("next_charge", incomplete.next_charge.to_string()),
                ],
            )),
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
                    return Err(failure(
                        Code::RuntimeInvariant,
                        CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                        [("reason", format!("{cause:?}"))],
                    ));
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
                Err(reward_incomplete_failure(cause.as_ref(), meter))
            }
            #[cfg(seam_probe)]
            FamilyOutcome::__SeamProbe => unreachable!("probe outcome is not constructed"),
        }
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
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    // An invariant's checked body reads no `pre(..)`, so every model read
    // observes `current` (FR-104).
    let reads = std::collections::BTreeMap::new();
    Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        current,
        None,
        Some(&reads),
        meter,
        package.graph().evaluator_dispatch_tables(),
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
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let reads = std::collections::BTreeMap::new();
    Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        current,
        None,
        Some(&reads),
        meter,
        package.graph().evaluator_dispatch_tables(),
    )
    .with_enclosing_row(row.name())
    .run(row.body().root(), row.slots(), bindings)
}

/// FR-138 (ADR-020 AX-1): evaluate one history update `row` of `package`
/// through the one clause evaluator (FR-107), as a postcondition-kind body
/// over the step: its model reads observe `post`, except inside `pre(..)`,
/// where they observe `pre`, as the row's own `reads` say. `bindings` fill
/// the row's parameters in order, `self` (the receiver) first.
pub fn evaluate_history_update(
    package: &CheckedPackage,
    row: &filament_checked::model::refinement::CheckedRow,
    (pre, post): (&ObjectEnvironment, &ObjectEnvironment),
    bindings: Vec<Value>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let reads: std::collections::BTreeMap<_, _> = row
        .reads()
        .map(|(location, observation)| {
            let observation = match observation {
                filament_checked::model::observation::Observation::Current => {
                    fsl_semantics::model::clause_observation::Observation::Current
                }
                filament_checked::model::observation::Observation::Pre => {
                    fsl_semantics::model::clause_observation::Observation::Pre
                }
                filament_checked::model::observation::Observation::Post => {
                    fsl_semantics::model::clause_observation::Observation::Post
                }
            };
            (location.clone(), observation)
        })
        .collect();
    Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        post,
        Some(pre),
        Some(&reads),
        meter,
        package.graph().evaluator_dispatch_tables(),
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
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let fault = |invariant| InternalFault::new("S6a", invariant);
    let count = relation.executions().len();
    if pre_components.len() != count || post_components.len() != count {
        return Err(fault("relation-binds-one-pre-and-post-state-per-execution"));
    }
    if arguments.len() != relation.body_parameters().len() {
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
        package.graph().evaluator_scope(),
        package.graph(),
        current,
        meter,
        package.graph().evaluator_dispatch_tables(),
    )
    .with_components(evaluate::ComponentReads {
        environments: post_components,
        pre_environments: Some(pre_components),
        reads: &reads,
        observations: Some(&observations),
    })
    .run(
        relation.typed_body().root().evaluator_node(),
        relation.body_parameters().len(),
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
    meter: &mut Meter,
) -> Result<ModelRelationEvaluation, InternalFault> {
    let arguments = bind_model_relation_transitions(
        relation.executions(),
        relation.body_parameters(),
        transitions,
        results,
    )?;
    let evaluation = evaluate_model_relation(
        package,
        relation,
        arguments,
        pre_components,
        post_components,
        meter,
    )?;
    settle_model_relation_evaluation(evaluation, meter)
}

#[ix_trace_rs::string_edge]
pub(crate) fn bind_model_relation_transitions(
    executions: &[(String, fsl_semantics::source::OperationKey)],
    parameters: &[(String, ValueType)],
    transitions: &[&ModelTransition],
    results: &[Option<&str>],
) -> Result<Vec<Value>, InternalFault> {
    let fault = |invariant| InternalFault::new("S6a", invariant);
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
        if transition.operation() != fsl_semantics::source::operation_text(operation) {
            return Err(fault("relation-transition-matches-its-operation"));
        }
        let (self_name, _) = parameters
            .get(slot)
            .ok_or_else(|| fault("relation-has-a-self-binder-per-execution"))?;
        if self_name != &format!("{variable}.self") {
            return Err(fault("relation-self-binders-follow-execution-order"));
        }
        let receiver = transition
            .receiver()
            .and_then(crate::simulation::model::encode::parse_reference)
            .ok_or_else(|| fault("relation-transition-receiver-decodes"))?;
        arguments.push(Value::Reference(receiver));
        slot += 1;
        if parameters
            .get(slot)
            .is_some_and(|(name, _)| name == &format!("{variable}.result"))
        {
            let (_, result_type) = &parameters[slot];
            arguments.push(
                results[index]
                    .and_then(|text| crate::hyper::decode(text, result_type))
                    .ok_or_else(|| fault("relation-transition-result-decodes"))?,
            );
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
                crate::hyper::decode(text, value_type)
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
    meter: &mut Meter,
) -> Result<ModelRelationEvaluation, InternalFault> {
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true))) => {
            Ok(ModelRelationEvaluation::Holds)
        }
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false))) => {
            Ok(ModelRelationEvaluation::Refuted)
        }
        FamilyOutcome::Evaluated(Outcome::Undefined(undefined)) => Ok(
            ModelRelationEvaluation::Undefined(crate::temporal::UndefinedCause::Kernel(undefined)),
        ),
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
        FamilyOutcome::Evaluated(Outcome::Refused(refusal)) => {
            Ok(ModelRelationEvaluation::Undetermined(
                crate::simulation::model::ClauseOutcome::KernelRefused(refusal),
            ))
        }
        FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)) => {
            Ok(ModelRelationEvaluation::Undetermined(
                crate::simulation::model::ClauseOutcome::Incomplete(incomplete),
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
                crate::simulation::model::ClauseOutcome::from_incomplete_cause(
                    cause.as_ref(),
                    meter,
                    evaluation.location.clone(),
                ),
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
    predicate: &(impl fsl_semantics::source::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    over: Option<filament_exact::ObjectReference>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    evaluate_state_predicate_with(package, predicate, current, over, Vec::new(), meter)
}

/// [`evaluate_state_predicate`] with the slots after `over` bound to
/// `further`, in order: the collection elements a timed guard part reads
/// (FR-230 "Quantified reads").
pub fn evaluate_state_predicate_with(
    package: &CheckedPackage,
    predicate: &(impl fsl_semantics::source::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    over: Option<filament_exact::ObjectReference>,
    further: Vec<Value>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    evaluate_state_predicate_with_reference_bindings(
        package, predicate, current, over, further, None, meter,
    )
}

/// [`evaluate_state_predicate_with`] with the model subject's FR-1000
/// reference-literal decisions. A fixed literal is constant; a created-object
/// literal is resolved against `current` at this state.
pub(crate) fn evaluate_state_predicate_with_reference_bindings(
    package: &CheckedPackage,
    predicate: &(impl fsl_semantics::source::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    over: Option<filament_exact::ObjectReference>,
    further: Vec<Value>,
    reference_bindings: Option<&crate::simulation::model::ReferenceBindings>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    evaluate_checked_state_predicate(
        package,
        predicate.body(),
        predicate.slots(),
        current,
        over.map(Value::Reference)
            .into_iter()
            .chain(further)
            .collect(),
        reference_bindings,
        meter,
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
    arguments: Vec<Value>,
    reference_bindings: Option<&crate::simulation::model::ReferenceBindings>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let reads = std::collections::BTreeMap::new();
    let machine = Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        current,
        None,
        Some(&reads),
        meter,
        package.graph().evaluator_dispatch_tables(),
    );
    let machine = match reference_bindings {
        Some(bindings) => machine.with_reference_bindings(bindings),
        None => machine,
    };
    machine.run(
        body.ok_or_else(|| InternalFault::new("FR-940", "source-predicate-has-checked-body"))?
            .evaluator_node(),
        slots,
        arguments,
    )
}

/// FR-702: evaluate one checked model operation contract against its
/// admitted invocation. `requires` reads the pre-state; `ensures` reads the
/// post-state and may bind the operation result.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub fn evaluate_operation_contract<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    package: &CheckedPackage,
    clause: &filament_checked::model::operation_clause::CheckedOperationClause,
    observations: &fsl_semantics::model::observation::OperationContractObservations<O>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    use filament_semantic_value::location::OperationClauseKind;

    let mut bindings = Vec::with_capacity(clause.parameters().len());
    let mut reference_origins = Vec::with_capacity(clause.parameters().len());
    bindings.push(Value::Reference(observations.self_reference.clone()));
    reference_origins.push(match &observations.self_population {
        Some(population) => ReferenceOrigins::from_occurrences(vec![ProtocolReferenceOccurrence {
            path: Vec::new(),
            population: population.clone(),
        }])
        .with_locus(fsl_semantics::model::object_environment::ReferenceOriginLocus::Receiver),
        None => ReferenceOrigins::default(),
    });
    if clause.has_result() {
        let Some(result) = &observations.result else {
            return Err(InternalFault::new(
                "FR-702",
                "ensures-result-binding-is-admitted",
            ));
        };
        bindings.push(result.clone());
        reference_origins.push(observations.value_origins.result.clone());
    }
    for (name, value) in &observations.parameters {
        bindings.push(value.clone());
        reference_origins.push(
            observations
                .value_origins
                .parameters
                .get(name)
                .cloned()
                .unwrap_or_default(),
        );
    }
    if bindings.len() != clause.parameters().len() {
        return Err(InternalFault::new(
            "FR-702",
            "operation-contract-bindings-match-checked-slots",
        ));
    }

    let (current, pre) = operation_contract_context(clause.kind(), observations);
    // A requires clause's current observation is already the invocation's
    // pre-state. Its checked reads are marked Pre by the clause checker, but
    // there is no separate `pre(...)` read in that context (checking rejects
    // those). Omitting the read map keeps those ordinary reads on `current`.
    let reads = (clause.kind() == OperationClauseKind::Ensures).then(|| {
        clause
            .reads()
            .map(|(location, observation)| {
                let observation = match observation {
                    filament_checked::model::observation::Observation::Current => {
                        fsl_semantics::model::clause_observation::Observation::Current
                    }
                    filament_checked::model::observation::Observation::Pre => {
                        fsl_semantics::model::clause_observation::Observation::Pre
                    }
                    filament_checked::model::observation::Observation::Post => {
                        fsl_semantics::model::clause_observation::Observation::Post
                    }
                };
                (location.clone(), observation)
            })
            .collect()
    });
    Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        current,
        pre,
        reads.as_ref(),
        meter,
        package.graph().evaluator_dispatch_tables(),
    )
    .with_reference_origins(reference_origins)
    .run(clause.body().root(), clause.slots(), bindings)
}

/// Borrow the original pre/post authority for either stored or borrowed
/// invocation observations. This never reconstructs or clones fixed O.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn operation_contract_context<
    'observation,
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    kind: filament_semantic_value::location::OperationClauseKind,
    observations: &'observation fsl_semantics::model::observation::OperationContractObservations<O>,
) -> (
    &'observation ObjectEnvironment,
    Option<&'observation ObjectEnvironment>,
) {
    use filament_semantic_value::location::OperationClauseKind;
    match kind {
        OperationClauseKind::Requires => (&observations.pre.borrow().environment, None),
        OperationClauseKind::Ensures => (
            &observations.post.borrow().environment,
            Some(&observations.pre.borrow().environment),
        ),
    }
}

/// Run the original checked state body over its already funded native roots
/// and borrowed original observation/read table. The actual clause owner has
/// already resolved its identity; the same authored population bounds still
/// refuse before entering its native Machine.
pub(crate) fn evaluate_state_clause_frame_diagnostic<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    package: &CheckedPackage,
    clause: &fsl_semantics::source::CheckedStateClause,
    observations: &fsl_semantics::model::observation::AdmittedObservations<O>,
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    invocation: (
        &mut Meter,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, InternalFault> {
    evaluate_state_clause_frame_diagnostic_using(
        package,
        clause,
        observations,
        frame,
        invocation,
        owner,
        None,
    )
}

/// The same original native runner, requiring its authenticated prepared points.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(crate) fn evaluate_state_clause_frame_with_points_diagnostic<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    package: &CheckedPackage,
    clause: &fsl_semantics::source::CheckedStateClause,
    observations: &fsl_semantics::model::observation::AdmittedObservations<O>,
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    invocation: (
        &mut Meter,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: (
        &diagnostic::PreparedDiagnosticPoints<'_>,
        &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
    ),
) -> Result<
    fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>,
    fsl_foundation::diagnostic::DiagnosticFrameError,
> {
    let (points, copy_budget) = points;
    points.clear_invocation();
    use fsl_foundation::diagnostic::DiagnosticFrameError;
    if !points.authenticates_source_clause(package.graph(), owner)? {
        return Err(DiagnosticFrameError::Fault(InternalFault::new(
            "diagnostic-points",
            "source-points-belong-to-the-original-entry-graph",
        )));
    }
    points.covers_source_node(package.graph(), clause.body(), owner)?;
    points.before_invocation(owner)?;
    let result = evaluate_state_clause_frame_diagnostic_using(
        package,
        clause,
        observations,
        frame,
        invocation,
        owner,
        Some((points, copy_budget)),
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
fn evaluate_state_clause_frame_diagnostic_using<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    package: &CheckedPackage,
    clause: &fsl_semantics::source::CheckedStateClause,
    observations: &fsl_semantics::model::observation::AdmittedObservations<O>,
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    invocation: (
        &mut Meter,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: Option<(
        &diagnostic::PreparedDiagnosticPoints<'_>,
        &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
    )>,
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, InternalFault> {
    let (points, copies) = match points {
        Some((points, budget)) => (Some(points), Some(diagnostic::CopyAdmission::new(budget))),
        None => (None, None),
    };

    let (meter, session, identity) = invocation;
    use fsl_semantics::model::clause_observation::Observation;
    for bound in clause.population_bounds() {
        for instant in [&observations.current, &observations.pre, &observations.post]
            .into_iter()
            .flatten()
        {
            if let Some(refusal) =
                evaluate::authored_bound_refusal(&instant.borrow().environment, bound)?
            {
                return Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
                    cause: fsl_foundation::budget::DiagnosticStop::KernelRefused(refusal),
                    location: None,
                    locus: None,
                });
            }
        }
    }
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
    let body = clause.body();
    let fsl_foundation::diagnostic::ProtocolFrame {
        frame,
        reference_origins,
        unavailable,
        binder_slots,
    } = frame;
    if let Err(original) = owner.retain(24) {
        return Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
            cause: original.into(),
            location: None,
            locus: None,
        });
    }
    let stopped = std::cell::RefCell::new(None);
    let mut allocation = diagnostic::Allocation {
        owner,
        stopped: &stopped,
    };
    let denied = || diagnostic::allocation_stop(&stopped);
    let work = |units| diagnostic::work(owner, units);
    let storage = |bytes| diagnostic::storage(owner, bytes);
    let caller_capture = meter.take_charge_accounting().is_some();
    let machine = Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        &current.borrow().environment,
        pre,
        Some(clause.read_observations()),
        meter,
        package.graph().evaluator_dispatch_tables(),
    )
    .with_session_limits(session)
    .with_diagnostic_allocation(&mut allocation, &denied, &work, &storage, identity)
    .with_reference_origins(reference_origins);
    let machine = match points {
        Some(points) => machine.with_diagnostic_points(points),
        None => machine,
    };
    let machine = match copies.as_ref() {
        Some(copies) => machine.with_diagnostic_copies(copies),
        None => machine,
    };
    let result = machine.run_protocol_frame_diagnostic(
        body.evaluator_node(),
        frame,
        unavailable,
        binder_slots,
    );
    if !caller_capture {
        meter.disable_charge_accounting();
    }
    result
}

/// Run a native imported operation clause with already funded roots, the
/// original borrowed observations, and its original checked read table. No
/// evaluator-view copy or alternate read authority is constructed; requires
/// clauses deliberately have no separate pre(...) read map as on the ordinary
/// path. The caller retains the cache and funds every frame/metadata product.
/// No result, origin backing, observation or read table is cloned here.
pub(crate) fn evaluate_operation_contract_frame_diagnostic<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    package: &CheckedPackage,
    clause: &fsl_semantics::source::CheckedOperationClause,
    observations: &fsl_semantics::model::observation::OperationContractObservations<O>,
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    invocation: (
        &mut Meter,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, InternalFault> {
    evaluate_operation_contract_frame_diagnostic_using(
        package,
        clause,
        observations,
        frame,
        invocation,
        owner,
        None,
    )
}

/// The same original native runner, requiring its authenticated prepared points.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(crate) fn evaluate_operation_contract_frame_with_points_diagnostic<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    package: &CheckedPackage,
    clause: &fsl_semantics::source::CheckedOperationClause,
    observations: &fsl_semantics::model::observation::OperationContractObservations<O>,
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    invocation: (
        &mut Meter,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: (
        &diagnostic::PreparedDiagnosticPoints<'_>,
        &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
    ),
) -> Result<
    fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>,
    fsl_foundation::diagnostic::DiagnosticFrameError,
> {
    let (points, copy_budget) = points;
    points.clear_invocation();
    use fsl_foundation::diagnostic::DiagnosticFrameError;
    use fsl_semantics::source::StatePredicate;
    if !points.authenticates_source_clause(package.graph(), owner)? {
        return Err(DiagnosticFrameError::Fault(InternalFault::new(
            "diagnostic-points",
            "source-points-belong-to-the-original-entry-graph",
        )));
    }
    points.covers_source_node(
        package.graph(),
        clause
            .body()
            .ok_or(DiagnosticFrameError::Fault(InternalFault::new(
                "FR-103",
                "checked-operation-clause-retains-body",
            )))?,
        owner,
    )?;
    points.before_invocation(owner)?;
    let result = evaluate_operation_contract_frame_diagnostic_using(
        package,
        clause,
        observations,
        frame,
        invocation,
        owner,
        Some((points, copy_budget)),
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
    clause: &fsl_semantics::source::CheckedOperationClause,
    observations: &fsl_semantics::model::observation::OperationContractObservations<O>,
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    invocation: (
        &mut Meter,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: Option<(
        &diagnostic::PreparedDiagnosticPoints<'_>,
        &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
    )>,
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, InternalFault> {
    let (points, copies) = match points {
        Some((points, budget)) => (Some(points), Some(diagnostic::CopyAdmission::new(budget))),
        None => (None, None),
    };

    let (meter, session, identity) = invocation;
    use filament_semantic_value::location::OperationClauseKind;
    use fsl_semantics::source::StatePredicate;
    let Some(body) = clause.body() else {
        return Err(InternalFault::new(
            "FR-103",
            "checked-operation-clause-retains-body",
        ));
    };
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
        binder_slots,
    } = frame;
    if let Err(original) = owner.retain(24) {
        return Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
            cause: original.into(),
            location: None,
            locus: None,
        });
    }
    let stopped = std::cell::RefCell::new(None);
    let mut allocation = diagnostic::Allocation {
        owner,
        stopped: &stopped,
    };
    let denied = || diagnostic::allocation_stop(&stopped);
    let work = |units| diagnostic::work(owner, units);
    let storage = |bytes| diagnostic::storage(owner, bytes);
    let caller_capture = meter.take_charge_accounting().is_some();
    let machine = Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        current,
        pre,
        reads,
        meter,
        package.graph().evaluator_dispatch_tables(),
    )
    .with_session_limits(session)
    .with_diagnostic_allocation(&mut allocation, &denied, &work, &storage, identity)
    .with_reference_origins(reference_origins);
    let machine = match points {
        Some(points) => machine.with_diagnostic_points(points),
        None => machine,
    };
    let machine = match copies.as_ref() {
        Some(copies) => machine.with_diagnostic_copies(copies),
        None => machine,
    };
    let result = machine.run_protocol_frame_diagnostic(
        body.evaluator_node(),
        frame,
        unavailable,
        binder_slots,
    );
    if !caller_capture {
        meter.disable_charge_accounting();
    }
    result
}

/// [`evaluate_state_predicate`] for an `on each` activation's `when` guard,
/// which binds the `over` parameter at slot 0 and the trigger binder at slot
/// 1, both to the one object `bound` the activation names (FR-337 "`on each`
/// activation at S3").
pub fn evaluate_activation_guard(
    package: &CheckedPackage,
    guard: &(impl fsl_semantics::source::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    bound: filament_exact::ObjectReference,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    evaluate_activation_guard_with_reference_bindings(package, guard, current, bound, None, meter)
}

/// [`evaluate_activation_guard`] with the model subject's FR-1000 literal
/// decisions. Temporal guards share the clause's admitted reference bindings
/// with its formula atoms and capture initializers.
#[implements("FR-1000-AC-5")]
pub(crate) fn evaluate_activation_guard_with_reference_bindings(
    package: &CheckedPackage,
    guard: &(impl fsl_semantics::source::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    bound: filament_exact::ObjectReference,
    reference_bindings: Option<&crate::simulation::model::ReferenceBindings>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let reads = std::collections::BTreeMap::new();
    let machine = Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        current,
        None,
        Some(&reads),
        meter,
        package.graph().evaluator_dispatch_tables(),
    );
    let machine = match reference_bindings {
        Some(bindings) => machine.with_reference_bindings(bindings),
        None => machine,
    };
    machine.run(
        guard
            .body()
            .ok_or_else(|| InternalFault::new("FR-940", "source-guard-has-checked-body"))?
            .evaluator_node(),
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
    Use(#[from] fsl_package::occurrence_source::UseSourceRefusal),
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub(crate) fn evaluate_holds_at_claim(
    package: &CheckedPackage,
    atom: &HoldsAtom,
    over: Value,
    captures: &[Value],
    objects: &ObjectEnvironment,
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<Evaluation, CallFailure> {
    let (clause, condition, slots) = source_condition_for_use(package.graph(), atom, claim)?;
    Machine::new(
        package.graph().evaluator_scope(),
        package.graph(),
        objects,
        meter,
        package.graph().evaluator_dispatch_tables(),
    )
    .run(
        condition.evaluator_node(),
        slots,
        holds_bindings(clause, over, captures),
    )
    .map_err(CallFailure::Fault)
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub(crate) fn evaluate_model_holds_at_claim(
    package: &CheckedPackage,
    atom: &HoldsAtom,
    over: Value,
    absent_population: Option<&str>,
    captures: &[Value],
    objects: &ObjectEnvironment,
    reference_bindings: &crate::simulation::model::ReferenceBindings,
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<Evaluation, CallFailure> {
    let (clause, condition, slots) = source_condition_for_use(package.graph(), atom, claim)?;
    let reads = std::collections::BTreeMap::new();
    let mut machine = Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        objects,
        None,
        Some(&reads),
        meter,
        package.graph().evaluator_dispatch_tables(),
    )
    .with_reference_bindings(reference_bindings);
    if let Some(population) = absent_population {
        let Value::Reference(key) = &over else {
            return Err(CallFailure::Fault(InternalFault::new(
                "FR-125",
                "absent-model-over-is-reference",
            )));
        };
        machine = machine.with_absent_key(0, population.to_owned(), key.clone());
        if clause.clause().trigger().is_some() {
            machine = machine.with_absent_key(1, population.to_owned(), key.clone());
        }
    }
    machine
        .run(
            condition.evaluator_node(),
            slots,
            holds_bindings(clause, over, captures),
        )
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
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<ClauseEvaluation, CallFailure> {
    let HoldsBinders { over, captures } = binders;
    let (clause, condition, slots) = source_condition_for_use(package.graph(), atom, claim)?;
    // `over` is slot 0 and the condition's receiver: a value read from
    // it is rooted at its declared object identity (FR-107 "The
    // receiver path").
    let subject = s6a::separation::ValuePathSubject::Object(over.clone());
    let mut trail = s6a::separation::Trail::new(observation.clone(), None);
    trail.receiver = Some(over.clone());
    trail.bindings.push(Some(subject.clone()));
    let (evaluation, trail) = Machine::new(
        package.graph().evaluator_scope(),
        package.graph(),
        objects,
        meter,
        package.graph().evaluator_dispatch_tables(),
    )
    .with_trail(trail)
    .run_traced(
        condition.evaluator_node(),
        slots,
        holds_bindings(clause, Value::Reference(over.clone()), captures),
    )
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
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<Evaluation, CallFailure> {
    let (guard, slots) = source_clause_for_use(package.graph(), clause, claim)?
        .guard()
        .ok_or_else(|| CallFailure::Fault(InternalFault::new("S6a", "guard-resolved-by-clause")))?;
    Machine::new(
        package.graph().evaluator_scope(),
        package.graph(),
        objects,
        meter,
        package.graph().evaluator_dispatch_tables(),
    )
    .run(guard.evaluator_node(), slots, vec![over.clone(), over])
    .map_err(CallFailure::Fault)
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub(crate) fn evaluate_model_guard_at_claim(
    package: &CheckedPackage,
    clause: &NodeKey,
    over: Value,
    absent_population: Option<&str>,
    objects: &ObjectEnvironment,
    reference_bindings: &crate::simulation::model::ReferenceBindings,
    meter: &mut Meter,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<Evaluation, CallFailure> {
    let (guard, slots) = source_clause_for_use(package.graph(), clause, claim)?
        .guard()
        .ok_or_else(|| CallFailure::Fault(InternalFault::new("S6a", "guard-resolved-by-clause")))?;
    let reads = std::collections::BTreeMap::new();
    let mut machine = Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        objects,
        None,
        Some(&reads),
        meter,
        package.graph().evaluator_dispatch_tables(),
    )
    .with_reference_bindings(reference_bindings);
    if let Some(population) = absent_population {
        let Value::Reference(key) = &over else {
            return Err(CallFailure::Fault(InternalFault::new(
                "FR-125",
                "absent-model-over-is-reference",
            )));
        };
        for slot in [0, 1] {
            machine = machine.with_absent_key(slot, population.to_owned(), key.clone());
        }
    }
    machine
        .run(guard.evaluator_node(), slots, vec![over.clone(), over])
        .map_err(CallFailure::Fault)
}

/// The most formula uses a pre-order walk of a source formula visits: the
/// view's own bound (FR-515 `FormulaTooLarge`), so the source route names no
/// atom the package's view could not list.
const FORMULA_USES: u64 = fsl_package::checked_views::FORMULA_VISITS;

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
        clause: &fsl_semantics::source::TemporalClauseNode,
        atom: filament_checked::model::temporal::FormulaNodeId,
    ) -> Option<Self> {
        let evaluator_clause = clause.clause().evaluator_view();
        formula_uses(evaluator_clause.formula(), |_, id| id == atom).map(|(position, _)| Self {
            clause: clause.identity(),
            position,
        })
    }

    /// The source formula node this atom's position names in `clause`.
    fn source_node(
        &self,
        clause: &fsl_semantics::source::TemporalClauseNode,
    ) -> Option<filament_checked::model::temporal::FormulaNodeId> {
        let evaluator_clause = clause.clause().evaluator_view();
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
    graph: &'g fsl_semantics::CheckedGraph,
    clause: &NodeKey,
) -> Result<&'g fsl_semantics::source::TemporalClauseNode, CallFailure> {
    graph
        .temporal_clauses()
        .iter()
        .find(|found| found.identity() == *clause)
        .ok_or_else(|| {
            CallFailure::Fault(InternalFault::new(
                "S6a",
                "temporal-clause-resolved-by-package",
            ))
        })
}

#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
fn source_clause_for_use<'g>(
    graph: &'g fsl_semantics::CheckedGraph,
    clause: &NodeKey,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<&'g fsl_semantics::source::TemporalClauseNode, CallFailure> {
    graph
        .temporal_clauses()
        .iter()
        .find(|node| {
            node.identity() == *clause && claim.node() == clause && node.claim() == claim.origin()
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
    graph: &'g fsl_semantics::CheckedGraph,
    atom: &HoldsAtom,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<
    (
        &'g fsl_semantics::source::TemporalClauseNode,
        CheckedNode<'g>,
        usize,
    ),
    CallFailure,
> {
    let clause = source_clause_for_use(graph, &atom.clause, claim)?;
    let (condition, slots) = atom
        .source_node(clause)
        .and_then(|node| fsl_semantics::source::temporal_condition(clause, node.index()))
        .ok_or_else(|| {
            CallFailure::Fault(InternalFault::new("S6a", "holds-atom-resolved-by-clause"))
        })?;
    Ok((clause, condition, slots))
}

/// The source clause, checked condition and slot count of `atom`. A
/// position that is no `holds` use of the clause is a fault.
fn source_condition<'g>(
    graph: &'g fsl_semantics::CheckedGraph,
    atom: &HoldsAtom,
) -> Result<
    (
        &'g fsl_semantics::source::TemporalClauseNode,
        CheckedNode<'g>,
        usize,
    ),
    CallFailure,
> {
    let clause = source_clause(graph, &atom.clause)?;
    let (condition, slots) = atom
        .source_node(clause)
        .and_then(|node| fsl_semantics::source::temporal_condition(clause, node.index()))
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
fn holds_bindings(
    clause: &fsl_semantics::source::TemporalClauseNode,
    over: Value,
    captures: &[Value],
) -> Vec<Value> {
    let mut bindings = vec![over.clone()];
    if clause.clause().trigger().is_some() {
        bindings.push(over);
    }
    bindings.extend(captures.iter().cloned());
    bindings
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
    capture: &(impl fsl_semantics::source::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    bindings: Vec<Value>,
    absent: Option<(Vec<usize>, String)>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    evaluate_capture_with_reference_bindings(
        package, capture, current, bindings, absent, None, meter,
    )
}

/// [`evaluate_capture`] with the model subject's FR-1000 literal decisions.
#[implements("FR-1000-AC-5")]
pub(crate) fn evaluate_capture_with_reference_bindings(
    package: &CheckedPackage,
    capture: &(impl fsl_semantics::source::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    bindings: Vec<Value>,
    absent: Option<(Vec<usize>, String)>,
    reference_bindings: Option<&crate::simulation::model::ReferenceBindings>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let reads = std::collections::BTreeMap::new();
    let machine = Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        current,
        None,
        Some(&reads),
        meter,
        package.graph().evaluator_dispatch_tables(),
    );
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
            .ok_or_else(|| InternalFault::new("FR-940", "source-capture-has-checked-body"))?
            .evaluator_node(),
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
    guard: &(impl fsl_semantics::source::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    key: filament_exact::ObjectReference,
    binding: String,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    evaluate_activation_guard_at_absent_key_with_reference_bindings(
        package, guard, current, key, binding, None, meter,
    )
}

/// [`evaluate_activation_guard_at_absent_key`] with the model subject's
/// FR-1000 literal decisions.
pub(crate) fn evaluate_activation_guard_at_absent_key_with_reference_bindings(
    package: &CheckedPackage,
    guard: &(impl fsl_semantics::source::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    key: filament_exact::ObjectReference,
    binding: String,
    reference_bindings: Option<&crate::simulation::model::ReferenceBindings>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let reads = std::collections::BTreeMap::new();
    let machine = Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        current,
        None,
        Some(&reads),
        meter,
        package.graph().evaluator_dispatch_tables(),
    );
    let machine = match reference_bindings {
        Some(bindings) => machine.with_reference_bindings(bindings),
        None => machine,
    };
    machine.with_absent_parameters(vec![0, 1], binding).run(
        guard
            .body()
            .ok_or_else(|| InternalFault::new("FR-940", "source-guard-has-checked-body"))?
            .evaluator_node(),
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
    predicate: &(impl fsl_semantics::source::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    key: filament_exact::ObjectReference,
    binding: String,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    evaluate_state_predicate_at_absent_key_with_reference_bindings(
        package, predicate, current, key, binding, None, meter,
    )
}

/// [`evaluate_state_predicate_at_absent_key`] with the subject's FR-1000
/// reference-literal decisions.
pub(crate) fn evaluate_state_predicate_at_absent_key_with_reference_bindings(
    package: &CheckedPackage,
    predicate: &(impl fsl_semantics::source::StatePredicate + ?Sized),
    current: &ObjectEnvironment,
    key: filament_exact::ObjectReference,
    binding: String,
    reference_bindings: Option<&crate::simulation::model::ReferenceBindings>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let reads = std::collections::BTreeMap::new();
    let machine = Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        current,
        None,
        Some(&reads),
        meter,
        package.graph().evaluator_dispatch_tables(),
    );
    let machine = match reference_bindings {
        Some(bindings) => machine.with_reference_bindings(bindings),
        None => machine,
    };
    machine.with_absent_parameter(0, binding).run(
        predicate
            .body()
            .ok_or_else(|| InternalFault::new("FR-940", "source-predicate-has-checked-body"))?
            .evaluator_node(),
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
    body: &fsl_semantics::CheckedBody,
    mut frame: Vec<Option<Value>>,
    current: &ObjectEnvironment,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    frame.resize(body.frame_slots(frame.len()), None);
    let reads = std::collections::BTreeMap::new();
    Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        current,
        None,
        Some(&reads),
        meter,
        package.graph().evaluator_dispatch_tables(),
    )
    .run_frame(body.root().evaluator_node(), frame)
}

/// Evaluate the checked protocol frame before any result adapter drops its
/// value origins, original stop or occurrence, retaining binder charges.
/// The caller supplies the actual meter and explicit evaluation-session policy.
#[implements("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
pub(crate) fn evaluate_protocol_slot_native_frame(
    package: &CheckedPackage,
    body: &fsl_semantics::CheckedBody,
    frame: fsl_foundation::diagnostic::ProtocolFrame<evaluate::ReferenceOrigins>,
    current: &ObjectEnvironment,
    meter: &mut Meter,
    session: SessionLimits,
) -> Result<
    (
        Result<evaluate::DiagnosticRun, evaluate::UnavailableRead>,
        BinderCharges,
    ),
    InternalFault,
> {
    let fsl_foundation::diagnostic::ProtocolFrame {
        mut frame,
        reference_origins,
        unavailable,
        binder_slots,
    } = frame;
    frame.resize(body.frame_slots(frame.len()), None);
    let reads = std::collections::BTreeMap::new();
    let caller_capture = meter.take_charge_accounting().is_some();
    meter.enable_charge_accounting();
    let result = Machine::with_pre(
        package.graph().evaluator_scope(),
        package.graph(),
        current,
        None,
        Some(&reads),
        meter,
        package.graph().evaluator_dispatch_tables(),
    )
    .with_session_limits(session)
    .with_reference_origins(reference_origins)
    .run_protocol_frame_preserving::<true>(
        body.root().evaluator_node(),
        frame,
        unavailable,
        binder_slots,
    );
    if !caller_capture {
        meter.disable_charge_accounting();
    }
    result
}

/// Evaluate the same checked protocol body while retaining its native data.
///
/// Caller roots carry their original explicit reference origins. Unavailable
/// roots remain lazy reads; no value, population or missing-frame guard is
/// inferred. The request owner supplies work; the caller funds later retention.
#[implements("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
pub(crate) fn evaluate_protocol_slot_diagnostic(
    package: &CheckedPackage,
    body: &fsl_semantics::CheckedBody,
    frame: fsl_foundation::diagnostic::ProtocolFrame<evaluate::ReferenceOrigins>,
    current: &ObjectEnvironment,
    session: SessionLimits,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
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
        (session, identity),
        owner,
        None,
    )
}

/// The same original native runner, requiring its authenticated prepared points.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(crate) fn evaluate_protocol_slot_with_points_diagnostic(
    package: &CheckedPackage,
    body: &fsl_semantics::CheckedBody,
    frame: fsl_foundation::diagnostic::ProtocolFrame<evaluate::ReferenceOrigins>,
    current: &ObjectEnvironment,
    invocation: (
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: (
        &diagnostic::PreparedDiagnosticPoints<'_>,
        &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
    ),
) -> Result<
    fsl_foundation::diagnostic::DiagnosticEvaluation<evaluate::ReferenceOrigins>,
    fsl_foundation::diagnostic::DiagnosticFrameError,
> {
    let (points, copy_budget) = points;
    points.clear_invocation();
    use fsl_foundation::diagnostic::DiagnosticFrameError;
    if !points.authenticates_source(package.graph()) {
        return Err(DiagnosticFrameError::Fault(InternalFault::new(
            "diagnostic-points",
            "source-points-belong-to-the-original-entry-graph",
        )));
    }
    points.covers_source_body(package.graph(), body, owner)?;
    points.before_invocation(owner)?;
    let result = evaluate_protocol_slot_diagnostic_using(
        package,
        (body, None),
        frame,
        current,
        invocation,
        owner,
        Some((points, copy_budget)),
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
        &fsl_semantics::CheckedBody,
        Option<&filament_checked::model::function::FormedUnits>,
    ),
    frame: fsl_foundation::diagnostic::ProtocolFrame<evaluate::ReferenceOrigins>,
    current: &ObjectEnvironment,
    invocation: (
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: Option<(
        &diagnostic::PreparedDiagnosticPoints<'_>,
        &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
    )>,
) -> Result<
    fsl_foundation::diagnostic::DiagnosticEvaluation<evaluate::ReferenceOrigins>,
    InternalFault,
> {
    let (body, formed_units) = body;
    let (points, copies) = match points {
        Some((points, budget)) => (Some(points), Some(diagnostic::CopyAdmission::new(budget))),
        None => (None, None),
    };

    let (session, identity) = invocation;
    let fsl_foundation::diagnostic::ProtocolFrame {
        mut frame,
        reference_origins,
        unavailable,
        binder_slots,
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
    frame.resize(slots, None);
    let stopped = std::cell::RefCell::new(None);
    let mut allocation = diagnostic::Allocation {
        owner,
        stopped: &stopped,
    };
    let denied = || diagnostic::allocation_stop(&stopped);
    let work = |units| diagnostic::work(owner, units);
    let storage = |bytes| diagnostic::storage(owner, bytes);
    let reads = std::collections::BTreeMap::new();
    owner.with_invocation_meter(|meter| {
        let caller_capture = meter.take_charge_accounting().is_some();
        let machine = Machine::with_pre(
            package.graph().evaluator_scope(),
            package.graph(),
            current,
            None,
            Some(&reads),
            meter,
            package.graph().evaluator_dispatch_tables(),
        )
        .with_session_limits(session)
        .with_diagnostic_allocation(&mut allocation, &denied, &work, &storage, identity)
        .with_reference_origins(reference_origins);
        let machine = match points {
            Some(points) => machine.with_diagnostic_points(points),
            None => machine,
        };
        let machine = match copies.as_ref() {
            Some(copies) => machine.with_diagnostic_copies(copies),
            None => machine,
        };
        let seeded = match formed_units {
            Some(formed) => match copies.as_ref() {
                Some(copies) => machine.with_funded_formed_units(formed, copies),
                None => {
                    drop(machine);
                    Err(fsl_foundation::budget::DiagnosticStop::Fault(
                        InternalFault::new("S6a", "diagnostic-formed-seed-has-original-copy-owner"),
                    ))
                }
            },
            None => Ok(machine),
        };
        let result = match seeded {
            Ok(machine) => machine.run_protocol_frame_diagnostic(
                body.root().evaluator_node(),
                frame,
                unavailable,
                binder_slots,
            ),
            Err(cause) => {
                // Seeding is preparation before the native body starts. Its
                // original stop has no detected VM point; no later lookup,
                // location clone or meter charge may replace it.
                let _ = meter.take_charge_accounting();
                Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
                    cause,
                    location: None,
                    locus: None,
                })
            }
        };
        if !caller_capture {
            meter.disable_charge_accounting();
        }
        result
    })
}

/// FSpec FR-800: evaluate one checked `satisfies` or objective body of a
/// plan synthesis over `package`. `scope` is the unit's scope with the plan
/// value's records and operation enum declared
/// ([`fsl_semantics::source::CheckedPlan::scope`]), which the body's record
/// reads resolve against; `frame[0]` is the plan value. A plan value reads
/// no object, so the body observes no object environment.
pub fn evaluate_plan_body(
    package: &CheckedPackage,
    scope: &fsl_semantics::source::Scope,
    body: &fsl_semantics::CheckedBody,
    frame: Vec<Option<Value>>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    evaluate_plan_node(package, scope, body.root(), frame, meter)
}

/// Evaluate a checked subexpression of a plan body with the same scope,
/// local frame and meter as [`evaluate_plan_body`]. This lets a per-step
/// objective evaluate its sum separately from its constant offset.
/// Unlike `evaluate_bare_expression`, the node already belongs to the
/// checked source graph and needs its synthetic plan scope; it does not
/// construct a bytes-only expression projection or a second evaluator.
#[implements("FR-755-AC-2")]
pub fn evaluate_plan_node(
    package: &CheckedPackage,
    scope: &fsl_semantics::source::Scope,
    node: fsl_semantics::CheckedNode<'_>,
    mut frame: Vec<Option<Value>>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    frame.resize(node.body().frame_slots(frame.len()), None);
    let objects = ObjectEnvironment::default();
    let reads = std::collections::BTreeMap::new();
    let evaluator_scope = scope.evaluator_view();
    Machine::with_pre(
        &evaluator_scope,
        package.graph(),
        &objects,
        None,
        Some(&reads),
        meter,
        package.graph().evaluator_dispatch_tables(),
    )
    .for_plan_objective()
    .run_frame(node.evaluator_node(), frame)
}

/// Evaluate the declared function `function` of `package` on `arguments`,
/// one value per parameter in declared order, over no model state: the
/// function a `join predicate(..)` names is pure and reads only its
/// arguments (FR-206-AC-11). A `function` the package does not declare is an
/// internal fault, as the join was checked against the package.
pub fn evaluate_join_predicate(
    package: &CheckedPackage,
    function: &NodeKey,
    arguments: Vec<Value>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let state = package
        .graph()
        .evaluator_functions()
        .function_by_identity(function)
        .ok_or_else(|| InternalFault::new("S6a", "join-predicate-function-resolves"))?;
    let objects = ObjectEnvironment::default();
    Machine::new(
        package.graph().evaluator_scope(),
        package.graph(),
        &objects,
        meter,
        package.graph().evaluator_dispatch_tables(),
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
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: (
        &diagnostic::PreparedDiagnosticPoints<'_>,
        &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
    ),
) -> Result<
    fsl_foundation::diagnostic::DiagnosticEvaluation<evaluate::ReferenceOrigins>,
    fsl_foundation::diagnostic::DiagnosticFrameError,
> {
    use fsl_foundation::diagnostic::{DiagnosticEvaluation, DiagnosticFrameError, ProtocolFrame};
    let (points, copy_budget) = points;
    points.clear_invocation();
    if !points.authenticates_source(package.graph()) {
        return Err(DiagnosticFrameError::Fault(InternalFault::new(
            "diagnostic-points",
            "join-points-belong-to-the-original-entry-graph",
        )));
    }
    let body = package
        .graph()
        .diagnostic_join_function_with_work(
            function,
            &mut |units| {
                owner
                    .charge(
                        filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                            .work(filament_exact::Integer::from(units)),
                    )
                    .map_err(DiagnosticFrameError::Budget)
            },
            &mut |left, right| bare::admit_native_frame_key_comparison(left, right, owner),
        )?
        .ok_or_else(|| {
            DiagnosticFrameError::Fault(InternalFault::new(
                "S6a",
                "join-predicate-function-resolves",
            ))
        })?;
    points.covers_source_node(package.graph(), body, owner)?;
    points.before_invocation(owner)?;
    let state = package
        .graph()
        .evaluator_functions()
        .function_by_identity(function)
        .ok_or_else(|| {
            DiagnosticFrameError::Fault(InternalFault::new(
                "S6a",
                "join-predicate-function-resolves",
            ))
        })?;
    let count = state.slots().max(arguments.len());
    let bytes = count
        .checked_mul(
            std::mem::size_of::<Option<Value>>()
                + std::mem::size_of::<evaluate::ReferenceOrigins>(),
        )
        .and_then(|n| n.checked_add(2 * std::mem::size_of::<Vec<()>>()))
        .ok_or(DiagnosticFrameError::SizeOverflow)?;
    owner
        .charge(
            filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge).work(
                filament_exact::Integer::from(
                    u64::try_from(
                        count
                            .checked_mul(2)
                            .ok_or(DiagnosticFrameError::SizeOverflow)?,
                    )
                    .map_err(|_| DiagnosticFrameError::SizeOverflow)?,
                ),
            ),
        )
        .map_err(DiagnosticFrameError::Budget)?;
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
    frame.resize(count, None);
    origins.resize_with(count, evaluate::ReferenceOrigins::default);
    let frame = ProtocolFrame {
        frame,
        reference_origins: origins,
        unavailable: std::collections::BTreeMap::new(),
        binder_slots: std::collections::BTreeMap::new(),
    };
    let objects = ObjectEnvironment::default();
    let result = evaluate_protocol_slot_diagnostic_using(
        package,
        (body.body(), Some(state.formed_units())),
        frame,
        &objects,
        invocation,
        owner,
        Some((points, copy_budget)),
    )
    .map_err(DiagnosticFrameError::Fault);
    if matches!(&result, Ok(DiagnosticEvaluation::Completed { .. })) {
        points.clear_invocation();
    }
    result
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
#[derive(Clone, Debug, Eq, PartialEq)]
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
/// `CheckedExpression`'s private state, so it needs no `check` accessor.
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
/// charge, as `invalid_runtime_input`/`wrong-value-kind`.
pub fn admit_arguments(
    parameters: &[(String, ValueType)],
    arguments: &[Value],
    objects: &ObjectEnvironment,
    types: &TypeEnvironment,
    run: &mut SuppliedRun,
) -> Result<(), CallFailure> {
    admit_argument_values(parameters, arguments, objects, types, run)?;
    // FR-049-AC-2: the object environment is caller input too, admitted
    // whole against the package's own declarations before any charge. A
    // cancellation during it names the position after the last argument.
    slot_admission::admit_objects(objects, types, run, parameters.len())
}

/// [`admit_arguments`] for an entry whose caller passes no supplied-value run:
/// the run has the default limits and polls the cancel handle installed on
/// `meter`, so a handle cancelled before the call stops admission before any
/// charge.
fn admit_arguments_under_meter(
    parameters: &[(String, ValueType)],
    arguments: &[Value],
    objects: &ObjectEnvironment,
    types: &TypeEnvironment,
    meter: &Meter,
) -> Result<(), CallFailure> {
    let cancel = meter.cancel().cloned().unwrap_or_default();
    let mut run = SuppliedRun::new(SuppliedLimits::default(), cancel)
        .map_err(|stop| CallFailure::from(SuppliedFailure::Stop(stop)))?;
    admit_arguments(parameters, arguments, objects, types, &mut run)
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
                    let Some(entries) = crate::value::ordered_map_entries(map) else {
                        return Err(CallFailure::Fault(InternalFault::new(
                            "FR-650",
                            "admitted-map-key-has-canonical-order",
                        )));
                    };
                    pending.extend(entries.into_iter().rev().map(|(_, value)| value));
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
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let mismatch = || InternalFault::new("S6a", "family-and-evaluation-environment-disagree");
    let (outcome, location, losses, frame_depth, peak_live_occurrences) = match (family, env) {
        (S6aFamilyKind::Value, EvaluationTarget::Value(env)) => {
            let outcome =
                fsl_semantics::check::ValueFunctionFamily::evaluate(identity, env, meter)?;
            (
                outcome.into(),
                env.location.take(),
                std::mem::take(&mut env.losses),
                env.frame_depth,
                env.peak_live_occurrences,
            )
        }
        (S6aFamilyKind::ProtocolClause, EvaluationTarget::ProtocolClause(env)) => {
            let outcome =
                fsl_semantics::check::ProtocolClauseFamily::evaluate(identity, env, meter)?;
            (
                outcome.into(),
                env.location.take(),
                std::mem::take(&mut env.losses),
                0,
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
    Ok(Evaluation {
        outcome,
        location,
        losses,
        frame_depth,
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
    package: &fsl_package::CheckedPackage,
    location: &filament_semantic_value::location::ExpressionLocation,
) -> Option<filament_semantic_value::provenance::OccurrenceKey> {
    let graph = package.graph();
    let expression = filament_exact::Role::new("expression");
    let mut found = graph
        .occurrences()
        .filter(|(node, origin, at)| {
            *at == location
                && *origin.role() == expression
                && graph
                    .semantic_graph()
                    .node(node.clone())
                    .is_some_and(|n| n.node_tag() != fsl_semantics::source::NodeTag::Value)
        })
        .map(|(node, origin, _)| {
            filament_semantic_value::provenance::OccurrenceKey::new(node.clone(), origin)
        });
    let only = found.next()?;
    found.next().is_none().then_some(only)
}

/// `call` and `evaluate` over a
/// [`CheckedPackage`] (ADR-011 §4, ADR-013 T-1, AD-016 Owner decision 6).
/// Once `CheckedPackage` is `fsl-package`'s own foreign type (X-7), an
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
        slot: &fsl_package::CheckedUseLocationSlot,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        context: Option<(
            &filament_semantic_value::provenance::OccurrenceKey,
            &mut fsl_package::NativeJoinBudget,
        )>,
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
        meter: &mut Meter,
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
        meter: &mut Meter,
        options: ApplicationObservationOptions,
    ) -> ApplicationObservation;

    /// [`Self::call`] under the caller's supplied-value `run` (FR-277): the
    /// final membership of every argument spends the run's cumulative
    /// admission budget A one event at a time and polls the run's original
    /// [`filament_exact::Cancel`]. A stop of the admission phase is
    /// [`CallFailure::Supplied`] (or [`CallFailure::UnsupportedHelper`])
    /// with zero evaluation consumption: `meter` is untouched and no
    /// `FunctionCall` charge is made. [`Self::call`] is this method at the
    /// default [`SuppliedLimits`] over a handle nobody cancels.
    fn call_supplied(
        &self,
        function: &QualifiedName,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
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
        expression: &CheckedExpression,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure>;

    /// [`Self::evaluate`] with the caller's live-occurrence bound for any
    /// applications reached from the expression.
    fn evaluate_with_session_limits(
        &self,
        expression: &CheckedExpression,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        session: SessionLimits,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure>;

    /// Evaluate a checked expression as an independent `execute` entry.
    /// This applies standalone-entry rules before evaluation, including
    /// refusing `pre(...)` expressions that require a value-family context.
    /// Implementations without a separate standalone-entry policy inherit
    /// [`Self::evaluate_with_session_limits`].
    fn evaluate_execute_expression_with_session_limits(
        &self,
        expression: &CheckedExpression,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        session: SessionLimits,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        self.evaluate_with_session_limits(expression, arguments, objects, session, meter)
    }

    /// FR-390: select and evaluate one checked expression stored on a V2
    /// protocol node, admitting only the expression's exact binder sources
    /// before the shared S6a evaluator runs.
    ///
    /// The result carries the call's per-binder charge log (FR-520-AC-11). The
    /// call owns `meter`'s interval capture while it runs: an interval the
    /// caller had open at entry is drained without being added to the log, so
    /// the log is the call's own total, and capture is left enabled or
    /// disabled as the caller left it.
    fn evaluate_protocol_slot(
        &self,
        slot: &ProtocolSlot,
        supply: &ProtocolSupply<'_>,
        meter: &mut Meter,
    ) -> Result<ProtocolSlotEvaluation, CallFailure>;

    /// Evaluate a slot already selected by one admitted evaluation view.
    fn evaluate_selected_protocol_slot(
        &self,
        view: &fsl_package::AdmittedEvaluationView<'_>,
        selected: &fsl_package::SelectedProtocolTerm<'_, '_>,
        supply: &ProtocolSupply<'_>,
        meter: &mut Meter,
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
        meter: &mut Meter,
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
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        let _ = (clause, index, over, captures, objects, meter);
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
        absent_population: Option<&str>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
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
        meter: &mut Meter,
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
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure>;

    /// Evaluate a model behaviour's activation guard with FR-107 model-read accounting.
    /// `absent_population` applies the same absent key to both over and trigger
    /// binders, at the slots their checked form actually reads (FR-125).
    fn evaluate_model_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&str>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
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
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, TemporalUseFailure> {
        let _ = (claim, native_budget);
        self.evaluate_holds(atom, over, captures, objects, meter)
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
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, TemporalUseFailure> {
        let _ = (claim, native_budget);
        self.evaluate_package_capture(clause, index, over, captures, objects, meter)
            .map_err(TemporalUseFailure::Call)
    }

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_holds_for_use(
        &self,
        atom: &HoldsAtom,
        over: Value,
        absent_population: Option<&str>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, TemporalUseFailure> {
        let _ = (claim, native_budget);
        self.evaluate_model_holds(
            atom,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            meter,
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
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<ClauseEvaluation, TemporalUseFailure> {
        let _ = (claim, native_budget);
        self.evaluate_holds_traced(atom, binders, objects, observation, meter)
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
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, TemporalUseFailure> {
        let _ = (claim, native_budget);
        self.evaluate_guard(clause, over, objects, meter)
            .map_err(TemporalUseFailure::Call)
    }

    /// Evaluate using the actual consuming claim and original native ledger.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&str>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, TemporalUseFailure> {
        let _ = (claim, native_budget);
        self.evaluate_model_guard(
            clause,
            over,
            absent_population,
            objects,
            reference_bindings,
            meter,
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
    /// `holds` atom of `clause`, is an `Err` fault that charges nothing.
    fn evaluate_hyper_holds(
        &self,
        clause: &filament_checked::model::hyper::CheckedHyperClause,
        atom: filament_checked::model::temporal::FormulaNodeId,
        slots: Vec<crate::hyper::HyperSlot>,
        components: &[&ObjectEnvironment],
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure>;

    /// FR-487 "Evaluating a match conjunct": evaluate conjunct `conjunct` of
    /// `part` of the hyper clause `clause` over `labels`, the label vector
    /// `StepMatch` receives for `part`. A step label is the step's transition
    /// identity, so the conjunct reads no state.
    ///
    /// An out-of-range conjunct, a `labels` of the wrong length and a label
    /// text that does not decode at its declared type are each an `Err` fault
    /// that charges nothing.
    fn evaluate_step_predicate(
        &self,
        clause: &filament_checked::model::hyper::CheckedHyperClause,
        part: crate::hyper::MatchPart,
        conjunct: usize,
        labels: &[crate::hyper::StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure>;

    /// FR-107: evaluate one checked state clause over `observations`
    /// (FR-106's `AdmittedObservations`), the `ProtocolClause` S6a family's
    /// entry point beside [`Self::call`]'s `Value` one.
    ///
    /// Refuses `InputRefusal::UnknownClause` (naming `clause`) when the name
    /// resolves to no state clause, or `InputRefusal::ObservationsMismatch`
    /// when `observations` were admitted for a different clause, in either
    /// case without charging `meter`.
    ///
    /// FR-265: the result carries, beside the evaluation, what the
    /// evaluation recorded on the claim's own level: each decision and each
    /// quantifier stop report ([`ClauseEvaluation`]).
    #[implements("FR-107-AC-23")]
    fn evaluate_clause(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        meter: &mut Meter,
    ) -> Result<ClauseEvaluation, CallFailure> {
        self.evaluate_clause_with_observation(clause, observations, meter, None)
    }

    /// Evaluate once with explicit additional native consequent observation.
    /// Observation denial never changes semantic evaluation or its meter.
    #[implements("FR-107-AC-21", "FR-107-AC-22", "FR-107-AC-23")]
    fn evaluate_clause_observed(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        meter: &mut Meter,
        limits: ConsequentObservationLimits,
    ) -> Result<ClauseEvaluation, CallFailure> {
        self.evaluate_clause_with_observation(clause, observations, meter, Some(limits))
    }

    /// Shared implementation of the ordinary and observed clause entries.
    #[implements("FR-107-AC-21", "FR-107-AC-22", "FR-107-AC-23")]
    fn evaluate_clause_with_observation(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        meter: &mut Meter,
        limits: Option<ConsequentObservationLimits>,
    ) -> Result<ClauseEvaluation, CallFailure>;

    /// FR-107 "Clause sets": evaluate `clauses`, the state clauses of one
    /// invocation, one object or one state, each over its own admitted
    /// observations and with a fresh meter built from `limits`, and report
    /// the entries together with their combined outcome (FR-120).
    ///
    /// Invariants come first, then preconditions, then postconditions, each
    /// group in ascending name order. The preconditions stop at the first one
    /// that is not `Completed(true)` (FR-006's short-circuit): the ones after
    /// it are neither evaluated nor charged. Postconditions are evaluated only
    /// when every precondition is `Completed(true)`. Refuses as
    /// [`Self::evaluate_clause`] does for an unknown clause or mismatched
    /// observations, before evaluating any clause.
    fn evaluate_clause_set(
        &self,
        clauses: &[(
            QualifiedName,
            &fsl_semantics::model::observation::AdmittedObservations,
        )],
        limits: filament_exact::ScalarLimits,
    ) -> Result<ClauseSetEvaluation, CallFailure>;

    /// FR-366: evaluate every type-level invariant of this package once for
    /// every value of its type that `observations` reach, under the one
    /// `meter` for all of them. A false result is a logical violation
    /// located by its FSpec FR-207 runtime value path; a denied charge stops
    /// the evaluation with `Incomplete` and no result for the invariant
    /// whose charge was denied.
    ///
    /// The observations name no clause: `current` supplies the objects and
    /// their members, `parameters`, `result` and the observation of the
    /// invocation supply the invocation's values, and a state machine's
    /// context is the receiver of each side of the invocation.
    fn evaluate_value_invariants(
        &self,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        meter: &mut Meter,
    ) -> Result<ValueInvariantEvaluation, CallFailure>;

    /// FR-652: evaluate every type invariant over the reachable values in one
    /// admitted current snapshot, using FR-366 ordering and the supplied meter.
    fn evaluate_current_value_invariants(
        &self,
        current: &fsl_semantics::model::observation::Observation,
        meter: &mut Meter,
    ) -> Result<ValueInvariantEvaluation, CallFailure>;

    /// FR-652: evaluate a no-clause value-invariant request over its current
    /// snapshot and optional admitted invocation values.
    fn evaluate_value_invariant_selection(
        &self,
        observations: &fsl_semantics::model::observation::ValueInvariantObservations,
        meter: &mut Meter,
    ) -> Result<ValueInvariantEvaluation, CallFailure>;

    /// FR-268 (ADR-031 SW-13): check that `claim` separates the state
    /// clause `clause` over `observations`, charged to `meter`: step 1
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
        meter: &mut Meter,
    ) -> Result<Separation, CallFailure>;

    /// FR-115: check `invocation` (admitted by FR-106's checks 1 and 3 to
    /// 10) against the operation frame whose frame node identity is
    /// `frame`, through the `ProtocolClause` S6a family's `evaluate` hook.
    ///
    /// Refuses `InputRefusal::ObservationsMismatch` when `invocation` was
    /// admitted for a different frame, without charging `meter`. A frame
    /// identity this package does not resolve is `Err(CallFailure::Fault)`
    /// naming S6a, as for every S6a key.
    fn evaluate_frame(
        &self,
        frame: NodeKey,
        invocation: &fsl_semantics::model::observation::AdmittedInvocation<'_>,
        meter: &mut Meter,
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
        written: &fsl_semantics::source::Written,
        meter: &mut Meter,
    ) -> Result<Option<collection_write::WrittenCollection>, CallFailure>;
}

mod admitted_view_sealed {
    pub trait Sealed {}
}

impl admitted_view_sealed::Sealed for fsl_package::AdmittedEvaluationView<'_> {}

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
/// use fsl_package::TermHandle;
/// use fsl_semantics::source::{CheckedBody, CheckedNode};
/// fn from_checked(node: &CheckedNode<'_>, term: &CheckedBody) {
///     let _: TermHandle<'_, '_> = node.into();
///     let _: TermHandle<'_, '_> = term.into();
/// }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package::TermHandle;
/// use filament_exact::NodeKey;
/// fn from_node(node: NodeKey) { let _: TermHandle<'_, '_> = node.into(); }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package::TermHandle;
/// use fsl_package::AdmittedPackageRead;
/// fn from_read(read: &AdmittedPackageRead<'_>) { let _: TermHandle<'_, '_> = read.into(); }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package::TermHandle;
/// use fsl_semantics::library::ImportView;
/// fn from_import(view: &ImportView) { let _: TermHandle<'_, '_> = view.into(); }
/// ```
///
/// ```compile_fail,E0277
/// use fsl_package::TermHandle;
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
    /// The meter's interval capture is owned by the call as in
    /// [`CheckedPackageEvaluation::evaluate_protocol_slot`].
    fn evaluate_protocol_slot(
        &self,
        slot: &ProtocolSlot,
        supply: &ProtocolSupply<'_>,
        meter: &mut Meter,
    ) -> Result<ProtocolSlotEvaluation, CallFailure>;
}

impl AdmittedEvaluationViewEvaluation for fsl_package::AdmittedEvaluationView<'_> {
    fn evaluate_protocol_slot(
        &self,
        slot: &ProtocolSlot,
        supply: &ProtocolSupply<'_>,
        meter: &mut Meter,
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
        let descriptor = fsl_package::ProtocolSlotDescriptor::new(
            slot.node.clone(),
            slot.member.clone(),
            slot.index,
        );
        let selected = self
            .select_protocol_slot(&descriptor)
            .map_err(protocol_slot::resolve::selection_failure)?;
        selected
            .root()
            .package()
            .evaluate_selected_protocol_slot(self, &selected, supply, meter)
    }
}

/// What evaluating one state clause over its admitted observations reads
/// (FR-107): the resolved declaration, the clause's own and pre object
/// environments, the `self`/`result`/parameter bindings in slot order, and
/// a fresh trail naming the observations (FR-265).
struct ClauseSetup<'a> {
    declaration: &'a fsl_semantics::source::CheckedStateClause,
    current: &'a ObjectEnvironment,
    pre: Option<&'a ObjectEnvironment>,
    bindings: Vec<Value>,
    reference_origins: Vec<ReferenceOrigins>,
    trail: s6a::separation::Trail,
    receiver_path: Option<s6a::separation::RuntimeValuePath>,
}

/// FR-107: the state clause `clause` names, when `observations` were
/// admitted for it. Refuses `UnknownClause` or `ObservationsMismatch`
/// before any charge.
fn resolve_clause<'a>(
    package: &'a CheckedPackage,
    clause: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
) -> Result<&'a fsl_semantics::source::CheckedStateClause, CallFailure> {
    let name = clause
        .as_unqualified()
        .ok_or_else(|| InputRefusal::UnknownClause(clause.to_string()))?;
    let declaration = package
        .graph()
        .state_clause(name)
        .ok_or_else(|| InputRefusal::UnknownClause(clause.to_string()))?;
    if declaration.identity() != observations.clause {
        return Err(InputRefusal::ObservationsMismatch.into());
    }
    Ok(declaration)
}

impl<'a> ClauseSetup<'a> {
    fn of(
        package: &'a CheckedPackage,
        clause: &QualifiedName,
        observations: &'a fsl_semantics::model::observation::AdmittedObservations,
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

/// FR-107: bind a state clause whose reads take `observation`, whose slot
/// names are `parameters` (`self` first, then `result` when
/// `binds_result`, then the operation's parameters), over `observations`.
/// Both routes bind through here: the source route from its checked
/// declaration, the package route from the clause's admitted node (FR-940).
pub(super) fn bind_clause<'a>(
    observation: fsl_semantics::model::clause_observation::Observation,
    parameters: &[String],
    binds_result: bool,
    observations: &'a fsl_semantics::model::observation::AdmittedObservations,
) -> Result<ClauseBinding<'a>, CallFailure> {
    // The clause's own observation (FR-107): `current` for an
    // invariant, `post` for a postcondition, and `pre` for a
    // precondition, which reads every model read there and never the
    // post side (FR-104, FR-106), whether selected by `PreCall` or by
    // `Invocation`.
    let current = match observation {
        fsl_semantics::model::clause_observation::Observation::Current => {
            observations.current.as_ref()
        }
        fsl_semantics::model::clause_observation::Observation::Post => observations.post.as_ref(),
        fsl_semantics::model::clause_observation::Observation::Pre => observations.pre.as_ref(),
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
        let result = observations.result.clone().ok_or_else(|| {
            CallFailure::Fault(InternalFault::new("S6a", "postcondition-result-missing"))
        })?;
        bindings.push(result);
    }
    for parameter in remaining {
        let value = observations
            .parameters
            .iter()
            .find(|(name, _)| name == parameter)
            .map(|(_, value)| value.clone())
            .ok_or_else(|| {
                CallFailure::Fault(InternalFault::new("S6a", "clause-parameter-not-admitted"))
            })?;
        bindings.push(value);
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
                    invocation,
                    binding: s6a::separation::InvocationBinding::Receiver,
                })
        }
    };
    let binding = |binding: s6a::separation::InvocationBinding| {
        invocation
            .clone()
            .map(|invocation| s6a::separation::ValuePathSubject::Invocation {
                invocation,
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
    graph: &'g fsl_semantics::CheckedGraph,
    clause: &'g fsl_semantics::source::CheckedStateClause,
    quantifier: &filament_semantic_value::provenance::OccurrenceKey,
) -> Option<(
    Vec<fsl_semantics::source::CheckedNode<'g>>,
    fsl_semantics::source::CheckedNode<'g>,
)> {
    let key = quantifier.node();
    let location = graph.occurrence(key.clone(), quantifier.origin())?;
    let applies_quantify = matches!(
        graph
            .semantic_graph()
            .node(key.clone())
            .map(|node| node.body()),
        Some(fsl_semantics::source::BodyTerm::Application(
            fsl_semantics::source::ApplicationTerm {
                operator: fsl_semantics::source::Operator::Quantify,
                ..
            }
        ))
    );
    if !applies_quantify {
        return None;
    }
    // Depth-first over the decision-path node kinds, each pending node with
    // the `let` nodes above it.
    let mut pending = vec![(clause.body(), Vec::new())];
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
    expression: &CheckedExpression,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    session_limits: SessionLimits,
    meter: &mut Meter,
    entry: Entry,
) -> Result<Evaluation, CallFailure> {
    let Entry {
        admit_environment,
        reject_pre_outside_value_family,
    } = entry;
    if !expression.is_from_graph(package.graph()) {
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
    let mut run = SuppliedRun::new(SuppliedLimits::default(), filament_exact::Cancel::new())
        .map_err(|stop| CallFailure::from(SuppliedFailure::Stop(stop)))?;
    let types = package.graph().evaluator_scope().types();
    if admit_environment {
        admit_arguments(
            expression.parameters(),
            &arguments,
            objects,
            types,
            &mut run,
        )?;
    } else {
        admit_argument_values(
            expression.parameters(),
            &arguments,
            objects,
            types,
            &mut run,
        )?;
    }
    // An expression root incurs no call charge unless it reaches an
    // application (FR-262).
    let peak_live_occurrences = Arc::new(AtomicU64::new(0));
    let mut registry = Registry::new(
        PackageClosure::<&CheckedPackage, &CheckedExpression>::pre_admitted_with_session_limits(
            package,
            session_limits,
            Arc::clone(&peak_live_occurrences),
        ),
    );
    let mut evaluation = registry
        .begin_expression(expression, arguments, session_limits, objects, meter)?
        .run()?;
    evaluation.peak_live_occurrences = evaluation
        .peak_live_occurrences
        .max(peak_live_occurrences.load(Ordering::Relaxed));
    Ok(evaluation)
}

#[implements("FR-279-AC-6", "FR-403-AC-13")]
fn expression_has_pre(expression: &CheckedExpression) -> bool {
    use filament_checked::node::NodeKind;

    let mut pending = vec![expression.root()];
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
/// on the bytes route, and the call charges no `function.call`.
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
    clause: &fsl_package::SourceOperationClause,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    meter: &mut Meter,
) -> Result<Evaluation, CallFailure> {
    let function = package
        .select_source_operation_clause(anchor, clause)
        .map_err(protocol_slot::resolve::selection_failure)?;
    let graph = package.graph();
    admit_arguments_under_meter(
        function.parameters,
        &arguments,
        objects,
        graph.evaluator_scope().types(),
        meter,
    )?;
    let evaluator_formed_units = function.formed_units.evaluator_view();
    Machine::new(
        graph.evaluator_scope(),
        graph,
        objects,
        meter,
        graph.evaluator_dispatch_tables(),
    )
    .with_formed_units(&evaluator_formed_units)
    .run(function.body.evaluator_node(), function.slots, arguments)
    .map_err(CallFailure::Fault)
}

/// Call a checked package under an explicit live-occurrence session bound.
/// Argument admission and evaluation use the supplied run and meter exactly
/// as [`CheckedPackageEvaluation::call_supplied`] does.
pub fn call_checked_package_with_session_limits(
    package: &CheckedPackage,
    function: &QualifiedName,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    meter: &mut Meter,
    run: &mut SuppliedRun,
    session_limits: SessionLimits,
) -> Result<Evaluation, CallFailure> {
    let name = function
        .as_unqualified()
        .ok_or_else(|| InputRefusal::UnknownFunction(function.to_string()))?;
    let callable = package
        .graph()
        .evaluator_functions()
        .callable(name)
        .ok_or_else(|| InputRefusal::UnknownFunction(function.to_string()))?;
    admit_arguments(
        callable.parameters(),
        &arguments,
        objects,
        package.graph().evaluator_scope().types(),
        run,
    )?;
    // FR-401: the session owns this call's application stack and charges the
    // same meter the supplied-value run was admitted against.
    let peak_live_occurrences = Arc::new(AtomicU64::new(0));
    let mut registry = Registry::new(
        PackageClosure::<&CheckedPackage, &CheckedExpression>::pre_admitted_with_session_limits(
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
            meter,
        )?
        .run()?;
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
    expression: &CheckedExpression,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    meter: &mut Meter,
) -> Result<Evaluation, CallFailure> {
    evaluate_expression(
        package,
        expression,
        arguments,
        objects,
        SessionLimits::default(),
        meter,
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
    meter: &mut Meter,
) -> Result<Evaluation, CallFailure> {
    evaluate_hyper_holds_inner(
        package,
        clause,
        atom,
        slots,
        components,
        Some(reference_bindings),
        meter,
    )
}

fn evaluate_hyper_holds_inner(
    package: &CheckedPackage,
    clause: &filament_checked::model::hyper::CheckedHyperClause,
    atom: filament_checked::model::temporal::FormulaNodeId,
    slots: Vec<crate::hyper::HyperSlot>,
    components: &[&ObjectEnvironment],
    reference_bindings: Option<&[&crate::simulation::model::ReferenceBindings]>,
    meter: &mut Meter,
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
        package.graph().evaluator_scope(),
        package.graph(),
        first,
        meter,
        package.graph().evaluator_dispatch_tables(),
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
                machine = machine.with_absent_key(slot, population, key.clone());
                values.push(Value::Reference(key));
            }
        }
    }
    machine
        .run(condition.body().root(), count, values)
        .map_err(CallFailure::Fault)
}

/// Original source clause admission, S6a dispatch and raw result adapter,
/// with the explicitly lent ordinary native allocation capability.
#[implements("FR-1040-AC-13", "FR-262-AC-14", "FR-107-AC-23")]
pub(super) fn evaluate_source_clause_with_observation_using_allocation(
    package: &CheckedPackage,
    clause: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    meter: &mut Meter,
    limits: Option<ConsequentObservationLimits>,
    allocation: &mut dyn filament_exact::Reservation,
) -> Result<ClauseEvaluation, CallFailure> {
    let mut setup = ClauseSetup::of(package, clause, observations)?;
    setup.trail.consequents = limits.map(ConsequentObservation::new);
    let identity = setup.declaration.identity();
    // FR-380-AC-7: an observation listing more objects of a bounded
    // population the clause ranges over than its maximum refuses before
    // any charge, whether or not a `reaches` of the body is evaluated.
    for bound in setup.declaration.population_bounds() {
        for instant in [&observations.current, &observations.pre, &observations.post]
            .into_iter()
            .flatten()
        {
            if let Some(refusal) = evaluate::authored_bound_refusal(&instant.environment, bound)
                .map_err(CallFailure::Fault)?
            {
                return Ok(ClauseEvaluation::new(
                    evaluate::refused_evaluation(refusal),
                    setup.trail,
                    setup.receiver_path,
                ));
            }
        }
    }
    let mut env = s6a::protocol_clause::ProtocolClauseEnv::new(
        package.graph(),
        Some(setup.declaration),
        setup.current,
        setup.pre,
        setup.bindings,
        setup.trail,
    )
    .with_reference_origins(setup.reference_origins)
    .with_ordinary_allocation(allocation);
    let evaluation = evaluate_declaration(
        S6aFamilyKind::ProtocolClause,
        &identity,
        EvaluationTarget::ProtocolClause(&mut env),
        meter,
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

impl CheckedPackageEvaluation for CheckedPackage {
    #[implements("FR-531-AC-76")]
    fn evaluate_aggregate_component(
        &self,
        key: &NodeKey,
        slot: &fsl_package::CheckedUseLocationSlot,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        context: Option<(
            &filament_semantic_value::provenance::OccurrenceKey,
            &mut fsl_package::NativeJoinBudget,
        )>,
    ) -> Result<Option<Evaluation>, TemporalUseFailure> {
        let clause = match context {
            Some((claim, _)) => source_clause_for_use(self.graph(), key, claim)?,
            None => source_clause(self.graph(), key)?,
        };
        use fsl_package::CheckedUseLocationSlot as Slot;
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
            .aggregate_conditions(fsl_semantics::source::FormulaNodeId::from_arena_index(
                position,
            ))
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
            holds_bindings(clause, over, captures),
            None,
            meter,
        )
        .map(Some)
        .map_err(|fault| CallFailure::Fault(fault).into())
    }
    fn call(
        &self,
        function: &QualifiedName,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        let mut run = SuppliedRun::new(SuppliedLimits::default(), filament_exact::Cancel::new())
            .map_err(|stop| CallFailure::from(SuppliedFailure::Stop(stop)))?;
        self.call_supplied(function, arguments, objects, meter, &mut run)
    }

    fn call_observing_applications(
        &self,
        function: &QualifiedName,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        options: ApplicationObservationOptions,
    ) -> ApplicationObservation {
        let displaced_capture = meter.disable_charge_capture();
        let mut capture = OperationCapture::new(options);
        capture.start(meter);
        let mut observed = Vec::new();
        let mut unavailable_imported_call = false;
        let mut function_evaluations = 0;
        let mut function_case_limit_reached = false;
        let evaluation = (|| {
            let name = function
                .as_unqualified()
                .ok_or_else(|| InputRefusal::UnknownFunction(function.to_string()))?;
            let callable = self
                .graph()
                .evaluator_functions()
                .callable(name)
                .ok_or_else(|| InputRefusal::UnknownFunction(function.to_string()))?;
            let state = self
                .graph()
                .evaluator_functions()
                .function_by_identity(callable.identity())
                .ok_or_else(|| {
                    CallFailure::Fault(InternalFault::new("S6a", "evaluation-callable-unresolved"))
                })?;
            let cancel = meter.cancel().cloned().unwrap_or_default();
            let mut run = SuppliedRun::new(SuppliedLimits::default(), cancel)
                .map_err(|stop| CallFailure::from(SuppliedFailure::Stop(stop)))?;
            admit_arguments(
                callable.parameters(),
                &arguments,
                objects,
                self.graph().evaluator_scope().types(),
                &mut run,
            )?;
            if let Err(incomplete) = meter.charge(filament_exact::Charge::new(
                filament_exact::ChargePoint::FunctionCall,
            )) {
                return Ok(Evaluation {
                    outcome: FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)),
                    location: None,
                    losses: Vec::new(),
                    frame_depth: 0,
                    peak_live_occurrences: 0,
                });
            }
            capture.drain(meter, Some(state.body().location()));
            if options.function_case_limit == 0 {
                function_case_limit_reached = true;
                return Ok(Evaluation {
                    outcome: FamilyOutcome::Evaluated(Outcome::Incomplete(
                        filament_exact::Incomplete {
                            limit_kind: filament_exact::LimitKind::WorkUnits,
                            limit: 0,
                            consumed: 0,
                            next_charge: filament_exact::Integer::from(1_u64),
                            charge_point: filament_exact::ChargePoint::FunctionCall,
                        },
                    )),
                    location: Some(state.body().location().clone()),
                    losses: Vec::new(),
                    frame_depth: 0,
                    peak_live_occurrences: 0,
                });
            }
            function_evaluations = 1;
            Ok(Machine::observing_applications(
                self.graph().evaluator_scope(),
                self.graph(),
                objects,
                meter,
                self.graph().evaluator_dispatch_tables(),
                ApplicationObserver {
                    observed: &mut observed,
                    unavailable_imported_call: &mut unavailable_imported_call,
                    function_case_limit: options.function_case_limit,
                    function_evaluations: &mut function_evaluations,
                    function_case_limit_reached: &mut function_case_limit_reached,
                    capture: &mut capture,
                },
            )
            .run(state.body(), state.slots(), arguments)?)
        })();
        let ledger = capture.finish(meter);
        ApplicationObservation {
            evaluation,
            observed,
            unavailable_imported_call,
            function_evaluations,
            function_case_limit_reached,
            meter_totals: ChargeAmounts::from_meter(meter),
            ledger,
            displaced_capture,
        }
    }

    fn call_supplied(
        &self,
        function: &QualifiedName,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        run: &mut SuppliedRun,
    ) -> Result<Evaluation, CallFailure> {
        call_checked_package_with_session_limits(
            self,
            function,
            arguments,
            objects,
            meter,
            run,
            SessionLimits::default(),
        )
    }

    fn evaluate(
        &self,
        expression: &CheckedExpression,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        self.evaluate_with_session_limits(
            expression,
            arguments,
            objects,
            SessionLimits::default(),
            meter,
        )
    }

    #[implements("FR-279-AC-6", "FR-403-AC-13")]
    fn evaluate_with_session_limits(
        &self,
        expression: &CheckedExpression,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        session: SessionLimits,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        evaluate_expression(
            self,
            expression,
            arguments,
            objects,
            session,
            meter,
            Entry {
                admit_environment: true,
                reject_pre_outside_value_family: false,
            },
        )
    }

    #[implements("FR-279-AC-6", "FR-403-AC-13")]
    fn evaluate_execute_expression_with_session_limits(
        &self,
        expression: &CheckedExpression,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        session: SessionLimits,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        evaluate_expression(
            self,
            expression,
            arguments,
            objects,
            session,
            meter,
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
        meter: &mut Meter,
    ) -> Result<ProtocolSlotEvaluation, CallFailure> {
        let admitting = match supply.observation {
            Some(filament_semantic_value::admission::ObservationAdmission::Admitted(
                observation,
            )) if observation.is_for_package(self) => observation.evaluation_view(),
            _ => None,
        };
        let view = admitting.unwrap_or_else(|| self.evaluation_view());
        let descriptor = fsl_package::ProtocolSlotDescriptor::new(
            slot.node.clone(),
            slot.member.clone(),
            slot.index,
        );
        let selected = view
            .select_protocol_slot(&descriptor)
            .map_err(protocol_slot::resolve::selection_failure)?;
        self.evaluate_selected_protocol_slot(&view, &selected, supply, meter)
    }

    fn evaluate_selected_protocol_slot(
        &self,
        view: &fsl_package::AdmittedEvaluationView<'_>,
        selected: &fsl_package::SelectedProtocolTerm<'_, '_>,
        supply: &ProtocolSupply<'_>,
        meter: &mut Meter,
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
        let slot_supply::AdmittedSupply {
            mut frame,
            reference_origins,
            unavailable,
            binder_slots,
        } = slot_supply::admit_slot_supply(
            &slot_supply::CheckedHost {
                package: self,
                selected,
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
                    self.graph().evaluator_scope(),
                    self.graph(),
                    current,
                    None,
                    Some(&no_reads),
                    meter,
                    self.graph().evaluator_dispatch_tables(),
                )
                .with_reference_origins(reference_origins)
            };
        }
        // FR-390-AC-16: a reader-backed view evaluates every slot root, of
        // whatever kind, through its admitted projection on the one machine.
        // The call owns the meter's interval capture while it runs: a caller
        // interval open before the call is drained, and capture returns to
        // the state the caller left it in.
        let caller_capture = meter.take_charge_accounting().is_some();
        meter.enable_charge_accounting();
        let run: Result<_, CallFailure> = match selected.reader_slot() {
            None => {
                let body = selected.checked_body();
                frame.resize(body.frame_slots(frame.len()), None);
                machine!()
                    .run_protocol_frame(
                        body.root().evaluator_node(),
                        frame,
                        unavailable,
                        binder_slots,
                    )
                    .map_err(CallFailure::Fault)
            }
            Some(fsl_package::ReaderSlot::Projected(projection)) => {
                if selected
                    .sources()
                    .iter()
                    .any(|source| projection.local_slot(source.binder()) != Some(source.index()))
                {
                    Err(CallFailure::Fault(InternalFault::new(
                        "FR-390",
                        "reader-slot-binder-is-the-selected-frame-slot",
                    )))
                } else {
                    frame.resize(projection.frame_slots().max(frame.len()), None);
                    let root = evaluate::reader_source::ReaderNode::root(projection);
                    machine!()
                        .run_protocol_frame(root, frame, unavailable, binder_slots)
                        .map_err(CallFailure::Fault)
                }
            }
            Some(fsl_package::ReaderSlot::Unsupported(unsupported)) => {
                Err(unsupported_projection(unsupported))
            }
            Some(fsl_package::ReaderSlot::Fault(fault)) => Err(CallFailure::Fault(fault.clone())),
        };
        if !caller_capture {
            meter.disable_charge_accounting();
        }
        let (result, charges) = run?;
        match result {
            Ok(evaluation) => Ok(ProtocolSlotEvaluation::Evaluated(evaluation, charges)),
            Err((binder, cause, location, _)) => Ok(ProtocolSlotEvaluation::Unavailable {
                binder,
                cause,
                location,
                charges,
            }),
        }
    }

    fn evaluate_holds(
        &self,
        atom: &HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        let (clause, condition, slots) = source_condition(self.graph(), atom)?;
        Machine::new(
            self.graph().evaluator_scope(),
            self.graph(),
            objects,
            meter,
            self.graph().evaluator_dispatch_tables(),
        )
        .run(
            condition.evaluator_node(),
            slots,
            holds_bindings(clause, over, captures),
        )
        .map_err(CallFailure::Fault)
    }

    #[allow(clippy::too_many_arguments)] // each value is an explicit evaluation input
    fn evaluate_model_holds(
        &self,
        atom: &HoldsAtom,
        over: Value,
        absent_population: Option<&str>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        let (clause, condition, slots) = source_condition(self.graph(), atom)?;
        let reads = std::collections::BTreeMap::new();
        let mut machine = Machine::with_pre(
            self.graph().evaluator_scope(),
            self.graph(),
            objects,
            None,
            Some(&reads),
            meter,
            self.graph().evaluator_dispatch_tables(),
        )
        .with_reference_bindings(reference_bindings);
        if let Some(population) = absent_population {
            let Value::Reference(key) = &over else {
                return Err(CallFailure::Fault(InternalFault::new(
                    "FR-125",
                    "absent-model-over-is-reference",
                )));
            };
            machine = machine.with_absent_key(0, population.to_owned(), key.clone());
            if clause.clause().trigger().is_some() {
                machine = machine.with_absent_key(1, population.to_owned(), key.clone());
            }
        }
        machine
            .run(
                condition.evaluator_node(),
                slots,
                holds_bindings(clause, over, captures),
            )
            .map_err(CallFailure::Fault)
    }

    fn evaluate_holds_traced(
        &self,
        atom: &HoldsAtom,
        binders: HoldsBinders<'_>,
        objects: &ObjectEnvironment,
        observation: ObservationIdentity,
        meter: &mut Meter,
    ) -> Result<ClauseEvaluation, CallFailure> {
        let HoldsBinders { over, captures } = binders;
        let (clause, condition, slots) = source_condition(self.graph(), atom)?;
        // `over` is slot 0 and the condition's receiver: a value read from
        // it is rooted at its declared object identity (FR-107 "The
        // receiver path").
        let subject = s6a::separation::ValuePathSubject::Object(over.clone());
        let mut trail = s6a::separation::Trail::new(observation.clone(), None);
        trail.receiver = Some(over.clone());
        trail.bindings.push(Some(subject.clone()));
        let (evaluation, trail) = Machine::new(
            self.graph().evaluator_scope(),
            self.graph(),
            objects,
            meter,
            self.graph().evaluator_dispatch_tables(),
        )
        .with_trail(trail)
        .run_traced(
            condition.evaluator_node(),
            slots,
            holds_bindings(clause, Value::Reference(over.clone()), captures),
        )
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
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        let (guard, slots) = source_clause(self.graph(), clause)?
            .guard()
            .ok_or_else(|| {
                CallFailure::Fault(InternalFault::new("S6a", "guard-resolved-by-clause"))
            })?;
        Machine::new(
            self.graph().evaluator_scope(),
            self.graph(),
            objects,
            meter,
            self.graph().evaluator_dispatch_tables(),
        )
        .run(guard.evaluator_node(), slots, vec![over.clone(), over])
        .map_err(CallFailure::Fault)
    }

    fn evaluate_model_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&str>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        let (guard, slots) = source_clause(self.graph(), clause)?
            .guard()
            .ok_or_else(|| {
                CallFailure::Fault(InternalFault::new("S6a", "guard-resolved-by-clause"))
            })?;
        let reads = std::collections::BTreeMap::new();
        let mut machine = Machine::with_pre(
            self.graph().evaluator_scope(),
            self.graph(),
            objects,
            None,
            Some(&reads),
            meter,
            self.graph().evaluator_dispatch_tables(),
        )
        .with_reference_bindings(reference_bindings);
        if let Some(population) = absent_population {
            let Value::Reference(key) = &over else {
                return Err(CallFailure::Fault(InternalFault::new(
                    "FR-125",
                    "absent-model-over-is-reference",
                )));
            };
            for slot in [0, 1] {
                machine = machine.with_absent_key(slot, population.to_owned(), key.clone());
            }
        }
        machine
            .run(guard.evaluator_node(), slots, vec![over.clone(), over])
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
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        _native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, TemporalUseFailure> {
        evaluate_holds_at_claim(self, atom, over, captures, objects, meter, claim)
            .map_err(TemporalUseFailure::Call)
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_holds_for_use(
        &self,
        atom: &HoldsAtom,
        over: Value,
        absent_population: Option<&str>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        _native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, TemporalUseFailure> {
        evaluate_model_holds_at_claim(
            self,
            atom,
            over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            meter,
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
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        _native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<ClauseEvaluation, TemporalUseFailure> {
        evaluate_holds_traced_at_claim(self, atom, binders, objects, observation, meter, claim)
            .map_err(TemporalUseFailure::Call)
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        _native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, TemporalUseFailure> {
        evaluate_guard_at_claim(self, clause, over, objects, meter, claim)
            .map_err(TemporalUseFailure::Call)
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_model_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&str>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        _native_budget: &mut fsl_package::NativeJoinBudget,
    ) -> Result<Evaluation, TemporalUseFailure> {
        evaluate_model_guard_at_claim(
            self,
            clause,
            over,
            absent_population,
            objects,
            reference_bindings,
            meter,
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
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        evaluate_hyper_holds_inner(self, clause, atom, slots, components, None, meter)
    }

    fn evaluate_step_predicate(
        &self,
        clause: &filament_checked::model::hyper::CheckedHyperClause,
        part: crate::hyper::MatchPart,
        conjunct: usize,
        labels: &[crate::hyper::StepLabel<'_>],
        meter: &mut Meter,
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
            values.push(
                crate::hyper::slot_value(read, label)
                    .map_err(|_| fault("step-label-decodes-at-its-type"))?,
            );
        }
        let (condition, count) = predicate.condition();
        let no_objects: Vec<(filament_exact::ObjectReference, Vec<(&str, FieldValue)>)> =
            Vec::new();
        let objects = ObjectEnvironment::new(
            filament_semantic_value::object_closure::ObjectClosure::new(
                self.graph().evaluator_scope().types(),
                no_objects,
                &[],
            )
            .map_err(|_| fault("empty-object-closure-admits"))?,
        );
        Machine::new(
            self.graph().evaluator_scope(),
            self.graph(),
            &objects,
            meter,
            self.graph().evaluator_dispatch_tables(),
        )
        .run(condition.root(), count, values)
        .map_err(CallFailure::Fault)
    }

    #[implements("FR-107-AC-21", "FR-107-AC-22", "FR-107-AC-23")]
    #[implements("FR-1040-AC-13", "FR-262-AC-14")]
    fn evaluate_clause_with_observation(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        meter: &mut Meter,
        limits: Option<ConsequentObservationLimits>,
    ) -> Result<ClauseEvaluation, CallFailure> {
        evaluate_source_clause_with_observation_using_allocation(
            self,
            clause,
            observations,
            meter,
            limits,
            &mut fsl_foundation::native_allocation::NoQuotaReservation,
        )
    }

    fn evaluate_clause_set(
        &self,
        clauses: &[(
            QualifiedName,
            &fsl_semantics::model::observation::AdmittedObservations,
        )],
        limits: filament_exact::ScalarLimits,
    ) -> Result<ClauseSetEvaluation, CallFailure> {
        clause_set::evaluate(
            self,
            clauses,
            limits,
            self.graph().evaluator_scope().types(),
        )
    }

    fn evaluate_value_invariants(
        &self,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        meter: &mut Meter,
    ) -> Result<ValueInvariantEvaluation, CallFailure> {
        value_invariants::evaluate(self, observations, meter)
    }

    fn evaluate_current_value_invariants(
        &self,
        current: &fsl_semantics::model::observation::Observation,
        meter: &mut Meter,
    ) -> Result<ValueInvariantEvaluation, CallFailure> {
        value_invariants::evaluate_current(self, current, meter)
    }

    fn evaluate_value_invariant_selection(
        &self,
        observations: &fsl_semantics::model::observation::ValueInvariantObservations,
        meter: &mut Meter,
    ) -> Result<ValueInvariantEvaluation, CallFailure> {
        value_invariants::evaluate_selection(self, observations, meter)
    }

    fn check_separation(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        claim: WitnessClaim<'_>,
        meter: &mut Meter,
    ) -> Result<Separation, CallFailure> {
        let setup = ClauseSetup::of(self, clause, observations)?;
        let graph = self.graph();
        let declaration = setup.declaration;
        let Some((lets, quantifier)) = resolve_quantifier(graph, declaration, claim.quantifier)
        else {
            return Ok(Separation::Unmet(SeparationStep::Quantifier));
        };
        let reads: std::collections::BTreeMap<
            filament_semantic_value::location::ExpressionLocation,
            fsl_semantics::model::clause_observation::Observation,
        > = declaration
            .reads()
            .map(|(location, observation)| (location.clone(), observation))
            .collect();
        let evaluator_lets: Vec<_> = lets.iter().map(|node| node.evaluator_node()).collect();
        Machine::with_pre(
            graph.evaluator_scope(),
            graph,
            setup.current,
            setup.pre,
            Some(&reads),
            meter,
            graph.evaluator_dispatch_tables(),
        )
        .with_trail(setup.trail)
        .with_reference_origins(setup.reference_origins)
        .separate(
            declaration.slots(),
            setup.bindings,
            &evaluator_lets,
            quantifier.evaluator_node(),
            claim,
        )
        .map_err(CallFailure::Fault)
    }

    fn evaluate_collection_write(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        field: &str,
        written: &fsl_semantics::source::Written,
        meter: &mut Meter,
    ) -> Result<Option<collection_write::WrittenCollection>, CallFailure> {
        let setup = ClauseSetup::of(self, clause, observations)?;
        collection_write::evaluate(self.graph(), &setup, field, written, meter)
    }

    fn evaluate_frame(
        &self,
        frame: NodeKey,
        invocation: &fsl_semantics::model::observation::AdmittedInvocation<'_>,
        meter: &mut Meter,
    ) -> Result<FrameEvaluation, CallFailure> {
        if invocation.frame != frame {
            return Err(InputRefusal::ObservationsMismatch.into());
        }
        let mut env = s6a::protocol_clause::ProtocolClauseEnv::frame(self.graph(), invocation);
        let evaluation = evaluate_declaration(
            S6aFamilyKind::ProtocolClause,
            &frame,
            EvaluationTarget::ProtocolClause(&mut env),
            meter,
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
/// evaluated with a meter from `meter`.
///
/// # Errors
///
/// Refuses as [`CheckedPackageEvaluation::evaluate_clause`] does for an
/// unknown clause or mismatched observations; a fault of an evaluation.
pub(crate) fn source_post_targets(
    package: &CheckedPackage,
    clause: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    meter: &mut dyn FnMut(&mut dyn FnMut(&mut Meter)),
) -> Result<post_targets::PostTargets, CallFailure> {
    let setup = ClauseSetup::of(package, clause, observations)?;
    let graph = package.graph();
    let reads: std::collections::BTreeMap<_, _> = setup
        .declaration
        .reads()
        .map(|(location, observation)| (location.clone(), observation))
        .collect();
    let mut frame: Vec<Option<Value>> = setup.bindings.iter().cloned().map(Some).collect();
    frame.resize(setup.declaration.slots().max(frame.len()), None);
    let evaluator_body = setup.declaration.body().body().evaluator_view();
    post_targets::targets(
        evaluator_body.root(),
        setup.declaration.binds_result(),
        |node| {
            let mut outcome = None;
            meter(&mut |meter: &mut Meter| {
                outcome = Some(
                    Machine::with_pre(
                        graph.evaluator_scope(),
                        graph,
                        setup.current,
                        setup.pre,
                        Some(&reads),
                        meter,
                        graph.evaluator_dispatch_tables(),
                    )
                    .with_reference_origins(setup.reference_origins.clone())
                    .run_frame(node, frame.clone())
                    .map(|evaluation| evaluation.outcome)
                    .map_err(CallFailure::Fault),
                );
            });
            outcome.expect("the meter lease runs its evaluation")
        },
    )
}

#[cfg(all(test, not(feature = "allocation-counter-tests")))]
mod native_allocation_tests;

#[cfg(test)]
mod union_admission;

#[cfg(test)]
mod tests {
    use super::*;
    use filament_eval::{EvalOutcome, FamilyOutcome};
    use filament_exact::{Integer, LimitKind, Meter, ScalarLimits};
    use filament_semantic_value::catalog::projection::{FieldFormatter, ProjectionFailure};
    use filament_semantic_value::catalog::CatalogCode;
    use filament_semantic_value::catalog::Category;
    use filament_semantic_value::checking::CheckMode;
    use filament_semantic_value::checking::CheckingLimits;
    use filament_semantic_value::declaration::EnvironmentFailure;
    use filament_semantic_value::incomplete::IncompleteCoded;
    use fsl_forms::{Expression, FunctionDeclaration, TypeForm};
    use fsl_semantics::check::{PackageDeclarations, SCALAR_LIMITS_UNLIMITED};
    use ix_trace_rs::trace;

    #[derive(Debug)]
    struct FieldCause;

    impl IncompleteCoded for FieldCause {
        fn catalog_code(&self) -> CatalogCode {
            CatalogCode::new("incomplete_population", "missing-required-artifact")
        }

        fn project_incomplete_fields(
            &self,
            output: &mut FieldFormatter<'_>,
        ) -> Result<Option<()>, ProjectionFailure> {
            output.text("member", "sender")?;
            Ok(Some(()))
        }
    }

    #[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
    #[test]
    fn reward_snapshot_preserves_funded_fields() {
        let mut meter = Meter::new(crate::test_support::scalar_limits());
        let failure = reward_incomplete_failure(&FieldCause, &mut meter);
        assert_eq!(
            failure.semantic_incomplete.as_ref().unwrap().fields,
            Some([("member".to_owned(), "sender".to_owned())].into())
        );
        assert!(failure.meter_incomplete.is_none());
        assert!(meter.consumed(LimitKind::ProjectionBytes) > 0);
    }

    #[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
    #[test]
    fn reward_snapshot_exhaustion_preserves_typed_meter_incomplete() {
        let mut meter = Meter::new(ScalarLimits {
            projection_bytes: 0,
            ..crate::test_support::scalar_limits()
        });
        let failure = reward_incomplete_failure(&FieldCause, &mut meter);
        let incomplete = failure.meter_incomplete.as_ref().unwrap();
        assert_eq!(incomplete.limit_kind, LimitKind::ProjectionBytes);
        assert_eq!(incomplete.limit, 0);
        assert!(failure.semantic_incomplete.is_none());
    }

    /// FR-285-AC-3 (TC-769 step 3): `CallFailure::Input` exits 20 and
    /// `CallFailure::Fault` 30.
    #[trace("TC-769", "FR-285-AC-3")]
    #[test]
    fn tc_769_call_failures_exit_by_their_category() {
        let input = CallFailure::Input(InputRefusal::WrongValueKind { parameter: 0 });
        assert_eq!(input.category().exit_code(), 20);
        let fault = CallFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
            "S6a", "x",
        ));
        assert_eq!(fault.category().exit_code(), 30);
    }

    /// A membership query that reserved no storage is incomplete (exit 22),
    /// not a refused argument (exit 20) and not a fault.
    #[test]
    fn storage_failure_is_incomplete_not_a_refused_argument() {
        use filament_semantic_value::declaration::{StorageRequest, StorageUnit};
        for failure in [
            EnvironmentFailure::Allocation(StorageRequest::new(8, StorageUnit::AdditionalElements)),
            EnvironmentFailure::Capacity(StorageRequest::new(8, StorageUnit::Bytes)),
        ] {
            let storage = CallFailure::Storage {
                parameter: 1,
                failure,
            };
            assert_eq!(storage.category(), Category::Incomplete);
            assert_eq!(storage.category().exit_code(), 22);
        }
    }

    /// Each admission refusal maps to its catalog code: a missing name to
    /// `missing_declaration`, a wrong argument or role mapping to
    /// `invalid_runtime_input`, a dangling reference to `dangling_reference`.
    /// The enum's spelling equals the leaf's own `InputRefusal::code` string
    /// for every variant, so a backend reading the string agrees with FSL.
    #[test]
    fn input_refusal_code_maps_each_refusal_to_its_catalog_code() {
        use fsl_foundation::diagnostic::Code;
        let cases = [
            (
                InputRefusal::UnknownFunction("f".to_owned()),
                Code::MissingDeclaration,
            ),
            (
                InputRefusal::UnknownClause("c".to_owned()),
                Code::MissingDeclaration,
            ),
            (
                InputRefusal::Arity {
                    declared: 1,
                    supplied: 2,
                },
                Code::InvalidRuntimeInput,
            ),
            (
                InputRefusal::WrongValueKind { parameter: 0 },
                Code::InvalidRuntimeInput,
            ),
            (
                InputRefusal::DanglingReference { parameter: 0 },
                Code::DanglingReference,
            ),
            (
                InputRefusal::ObservationsMismatch,
                Code::InvalidRuntimeInput,
            ),
        ];
        for (refusal, code) in cases {
            assert_eq!(input_refusal_code(&refusal), code, "{refusal:?}");
            assert_eq!(code.as_str(), refusal.code(), "{refusal:?}");
        }
    }

    /// TC-384's own fixture: `id(x: Integer[0,10]): Integer[0,10] = x`.
    fn identity_function() -> FunctionDeclaration {
        let bound = || {
            TypeForm::builtin(
                fsl_forms::BuiltinType::Int,
                fsl_foundation::Span { start: 0, end: 0 },
            )
            .with_bounds(vec!["0".to_owned(), "10".to_owned()])
        };
        FunctionDeclaration::new(
            "id",
            vec![("x".to_owned(), bound())],
            bound(),
            None,
            Expression::name("x".to_owned()),
        )
    }

    /// TC-384 (FR-090-AC-3): the two S6a invariant breaks -- a consumed
    /// evaluation environment, and a checked identity the package does not
    /// resolve -- return `Err(InternalFault)` from the S6a seam itself
    /// (`ValueFunctionFamily::evaluate`), name stage `"S6a"`, carry category
    /// `Category::InternalFailure`, and never share one invariant
    /// identifier. Asserts `evaluate`'s own result directly, not
    /// `CheckedPackage::call`'s wrapping: the fault this test is about is
    /// produced entirely inside the seam, not by `call`'s own match arm.
    /// `EvaluationEnv`'s one real (non-test) constructor is `CheckedPackage::
    /// call`, which always builds a fresh one and calls `evaluate` exactly
    /// once, so reaching the consumed-environment and unknown-identity
    /// conditions here bypasses `call` the same way `family.rs`'s own
    /// `evaluate_faults_on_a_second_call_on_the_same_env` does.
    ///
    /// Previously: the consumed-environment case ended `CheckedPackage::
    /// call` in `unreachable!()`, and the unknown-identity case was folded
    /// into `InputRefusal::UnknownFunction` -- a purely internal invariant
    /// reported as an ordinary "no such function" input refusal to a caller
    /// who supplied nothing wrong. Neither survives this change.
    #[trace("FR-090-AC-3", "TC-384")]
    #[test]
    fn s6a_invariant_breaks_are_internal_faults_not_panics() {
        let graph = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.functions = vec![identity_function()];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("id(x: Integer[0,10]): Integer[0,10] = x checks cleanly");
        let identity = graph
            .function_identity("id")
            .expect("id is declared in this package");
        let package = fsl_package::CheckedPackage::link(graph);
        let objects = ObjectEnvironment::default();

        // Steps 2-3: one evaluation environment, carrying the arguments
        // [3], consumed by a first, real S6a call.
        let mut env = family::EvaluationEnv::new(
            &package,
            &objects,
            vec![Value::Integer(Integer::from(3_i64))],
        );
        let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
        let first =
            fsl_semantics::check::ValueFunctionFamily::evaluate(&identity, &mut env, &mut meter)
                .expect("the first call, with real arguments still present, evaluates cleanly");
        assert!(
            matches!(
                &first,
                EvalOutcome::Kernel(filament_exact::Outcome::Completed(Value::Integer(value)))
                    if *value == Integer::from(3_i64)
            ),
            "expected EvalOutcome::Kernel(Outcome::Completed(Integer(3))), got {first:?}",
        );

        // Step 4: a second S6a call on that same, now-consumed environment.
        let consumed_fault =
            fsl_semantics::check::ValueFunctionFamily::evaluate(&identity, &mut env, &mut meter)
                .expect_err(
                    "a second call on the same env, arguments already consumed, must fault",
                );
        assert_eq!(consumed_fault.stage(), "S6a");
        assert_eq!(consumed_fault.category(), Category::InternalFailure);
        assert_eq!(
            consumed_fault.invariant(),
            "evaluation-environment-arguments-already-consumed"
        );

        // Step 5: a fresh environment, called with a NodeKey naming no
        // function in this package.
        let unknown_identity = crate::test_ids::node_key([0xAB]);
        let mut fresh_env = family::EvaluationEnv::new(&package, &objects, Vec::new());
        let mut fresh_meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
        let unknown_fault = fsl_semantics::check::ValueFunctionFamily::evaluate(
            &unknown_identity,
            &mut fresh_env,
            &mut fresh_meter,
        )
        .expect_err("an identity this package never declared must fault");
        assert_eq!(unknown_fault.stage(), "S6a");
        assert_eq!(unknown_fault.category(), Category::InternalFailure);
        assert_eq!(
            unknown_fault.invariant(),
            "checked-identity-not-resolved-by-package"
        );

        assert_ne!(
            consumed_fault.invariant(),
            unknown_fault.invariant(),
            "the two invariant identifiers must differ"
        );
    }

    /// TC-385 step 1: an exhaustive `match` with no `_` arm over the S6a
    /// family kind, one arm per `ReferenceEvaluation` family and no
    /// `Relation` arm. A new `S6aFamilyKind` variant fails this to compile
    /// (`E0004`), and a `Relation` variant cannot be added without an arm
    /// here naming it.
    fn s6a_family_name(family: S6aFamilyKind) -> &'static str {
        match family {
            S6aFamilyKind::Value => "Value",
            S6aFamilyKind::ProtocolClause => "ProtocolClause",
        }
    }

    /// TC-428 (FR-096-AC-15): `not x` over `x: Boolean`, called through the S6a
    /// seam with an Integer argument that admission would have refused, breaks
    /// the checked-program invariant. The kernel `CheckedInvariant` stop is an
    /// `Err(InternalFault)` naming `S6a`/`checked-program-invariant`, never an
    /// `Ok` evaluation carrying a refusal.
    #[trace("FR-096-AC-15", "TC-428")]
    #[test]
    fn checked_invariant_is_an_internal_fault_at_s6a() {
        let boolean = || {
            TypeForm::builtin(
                fsl_forms::BuiltinType::Boolean,
                fsl_foundation::Span { start: 0, end: 0 },
            )
        };
        let graph = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.functions = vec![FunctionDeclaration::new(
                "flip",
                vec![("x".to_owned(), boolean())],
                boolean(),
                None,
                Expression::logical_not(Expression::name("x".to_owned())),
            )];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("flip(x: Boolean): Boolean = not x checks cleanly");
        let flip = graph.function_identity("flip").expect("flip is declared");
        let package = fsl_package::CheckedPackage::link(graph);
        let objects = ObjectEnvironment::default();
        let mut env = family::EvaluationEnv::new(
            &package,
            &objects,
            vec![Value::Integer(Integer::from(3_i64))],
        );
        let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
        let fault =
            fsl_semantics::check::ValueFunctionFamily::evaluate(&flip, &mut env, &mut meter)
                .expect_err("a checked-program invariant break is an internal fault");
        assert_eq!(fault.stage(), "S6a");
        assert_eq!(fault.category(), Category::InternalFailure);
        assert_eq!(fault.invariant(), "boolean-value-expected");
        assert_eq!(fault.kernel_cause(), None);
        assert_eq!(
            meter
                .admitted_charges()
                .iter()
                .map(|charge| charge.point)
                .collect::<Vec<_>>(),
            [filament_exact::ChargePoint::FunctionCall]
        );
        assert_eq!(
            fault.catalog_code(),
            filament_semantic_value::catalog::CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken"
            ),
            "FR-096-AC-15 names the code runtime_invariant"
        );
        let expression = package
            .graph()
            .check_expression(
                vec![("x".to_owned(), ValueType::Boolean)],
                &Expression::logical_not(Expression::name("x".to_owned())),
                None,
                CheckMode::Linked,
                CheckingLimits::default(),
            )
            .unwrap();
        for call in [false, true] {
            for argument in [Value::Integer(Integer::from(3_i64)), Value::Boolean(true)] {
                let invalid = matches!(argument, Value::Integer(_));
                let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
                let result = if call {
                    package.call(
                        &QualifiedName::unqualified("flip").unwrap(),
                        vec![argument],
                        &objects,
                        &mut meter,
                    )
                } else {
                    package.evaluate(&expression, vec![argument], &objects, &mut meter)
                };
                if invalid {
                    assert!(matches!(
                        result,
                        Err(CallFailure::Input(InputRefusal::WrongValueKind {
                            parameter: 0
                        }))
                    ));
                    assert!(meter.admitted_charges().is_empty());
                } else {
                    assert!(matches!(
                        result.unwrap().outcome,
                        FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                            Value::Boolean(false)
                        ))
                    ));
                }
            }
        }
    }

    /// TC-385 step 2: an exhaustive `match` with no `_` arm over a
    /// `FamilyOutcome<Value>`, naming exactly `Evaluated` and
    /// `FamilyEvaluated`. A third variant fails this to compile (`E0004`).
    fn outcome_arm(outcome: &FamilyOutcome<Value>) -> &'static str {
        match outcome {
            FamilyOutcome::Evaluated(_) => "Evaluated",
            FamilyOutcome::FamilyEvaluated(_) => "FamilyEvaluated",
        }
    }

    /// TC-385 (FR-090-AC-4): the S6a family kind has no `Relation` variant
    /// and the seam's family parameter has that type; `FamilyOutcome` has
    /// exactly two arms. Each S6a family kind, passed to the seam with a
    /// package that declares no item of that family, returns
    /// `Err(InternalFault)` naming S6a for the unresolved identity, not a
    /// panic. A declared identity passed through the same seam returns
    /// `FamilyOutcome::Evaluated`; `fsl-eval/tests/it/model_reference_queries.rs`'s
    /// TC-385 test takes the `FamilyEvaluated` arm through the seam.
    ///
    /// Also backs FR-062-AC-6's first sentence: that sentence is
    /// FR-090-AC-4 verbatim ("The Relation family has no evaluation hook,
    /// and S6a's input type admits no Relation node..."), so the test that
    /// demonstrates one demonstrates the other.
    #[trace("FR-090-AC-4", "TC-385", "FR-062-AC-6", "TC-160")]
    #[test]
    fn s6a_family_kind_admits_no_relation_and_family_outcome_has_two_arms() {
        let empty = fsl_package::CheckedPackage::link(
            {
                let mut declarations = PackageDeclarations::new(
                    fsl_semantics::check::fixture_source(),
                    "fixture".to_owned(),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                );
                declarations.types = filament_semantic_value::declaration::TypeEnvironment::new(
                    [crate::test_ids::declared_type()],
                    [],
                )
                .unwrap();
                declarations
            }
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::value::S6aRewardEvaluator,
            )
            .expect("an empty package checks cleanly"),
        );
        let objects = ObjectEnvironment::default();
        let undeclared = crate::test_ids::node_key([0xAB]);
        for kind in S6aFamilyKind::ALL {
            let name = s6a_family_name(kind);
            let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
            let fault = match kind {
                S6aFamilyKind::Value => {
                    let mut env = family::EvaluationEnv::new(&empty, &objects, Vec::new());
                    evaluate_declaration(
                        kind,
                        &undeclared,
                        EvaluationTarget::Value(&mut env),
                        &mut meter,
                    )
                }
                S6aFamilyKind::ProtocolClause => {
                    let mut env = s6a::protocol_clause::ProtocolClauseEnv::new(
                        empty.graph(),
                        None,
                        &objects,
                        None,
                        Vec::new(),
                        s6a::separation::Trail::new(
                            ObservationIdentity {
                                authority: String::new(),
                                identity: String::new(),
                            },
                            None,
                        ),
                    );
                    evaluate_declaration(
                        kind,
                        &undeclared,
                        EvaluationTarget::ProtocolClause(&mut env),
                        &mut meter,
                    )
                }
            }
            .expect_err("a package that declares no item of the family resolves no identity");
            assert_eq!(fault.stage(), "S6a", "{name}");
            assert_eq!(fault.category(), Category::InternalFailure, "{name}");
            assert_eq!(
                fault.invariant(),
                "checked-identity-not-resolved-by-package",
                "{name}"
            );
        }

        let graph = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.functions = vec![identity_function()];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("id(x: Integer[0,10]): Integer[0,10] = x checks cleanly");
        let identity = graph
            .function_identity("id")
            .expect("id is declared in this package");
        let package = fsl_package::CheckedPackage::link(graph);
        let mut env = family::EvaluationEnv::new(
            &package,
            &objects,
            vec![Value::Integer(Integer::from(3_i64))],
        );
        let mut meter = Meter::new(SCALAR_LIMITS_UNLIMITED);
        let evaluation = evaluate_declaration(
            S6aFamilyKind::Value,
            &identity,
            EvaluationTarget::Value(&mut env),
            &mut meter,
        )
        .expect("a declared identity evaluates");
        assert_eq!(outcome_arm(&evaluation.outcome), "Evaluated");
        assert!(
            matches!(
                &evaluation.outcome,
                FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(Value::Integer(value)))
                    if *value == Integer::from(3_i64)
            ),
            "{:?}",
            evaluation.outcome
        );
    }
}

#[cfg(all(test, not(feature = "allocation-counter-tests")))]
mod quantifier_stop_tests;
