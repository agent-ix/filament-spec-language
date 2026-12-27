// SPDX-License-Identifier: AGPL-3.0-or-later
//! The S6a value evaluator (ADR-011 §6.1 layer 5).
//!
//! The layer-3 value semantics this evaluator runs over -- the §6.2
//! `semantic_value` submodules live in the `fsl-semantics` crate's own
//! `value` module (X-6b); `model::model_query` lives in its `model` module.
//! This module re-exports none of them (ADR-011 §7.2): callers name them at
//! `fsl_semantics::value::...` or `fsl_semantics::model::...`. It holds
//! `value::expression`, which `fsl-eval` takes at X-8, and re-exports only
//! its own items. The layer-4 `CheckedPackage` it evaluates is
//! `fsl_package_base::CheckedPackage` (X-7), re-exported by none of this
//! crate.

pub mod collections;
pub mod composite;
mod expression;
mod population_column;
pub use expression::{convert_exact_scalar, ScalarConversionStop};
pub use expression::{evaluate_clause_observing_named_sum, NamedSumObserver, NamedSumSite};
pub use population_column::{IntegerColumn, IntegerSubtotal};
pub mod stop;
pub use expression::{admitted_attribute_slot, AdmittedAttributeSlotError};

use filament_exact::{
    Bounds, Integer, IntegerInterval, MapValue, NumericMembershipFailure, PhysicalStop, Stop,
    StorageBudget, Value,
};

pub(crate) use expression::call_prepared_package_function;
pub use expression::call_prepared_package_function_with_run;
pub(crate) use expression::evaluate_bare_history_update;
pub(crate) use expression::evaluate_bare_model_capture;
pub(crate) use expression::evaluate_bound_frame;
#[cfg(feature = "test-support")]
pub use expression::evaluate_funded_state_clause;
pub(crate) use expression::evaluate_generated_package_protocol_slot;
#[cfg(test)]
pub(crate) use expression::evaluate_owned_package_protocol_frame_diagnostic;
pub(crate) use expression::evaluate_protocol_slot_diagnostic;
pub(crate) use expression::evaluate_source_clause_with_observation;
pub(crate) use expression::native_frame_keys_equal;
pub(crate) use expression::native_protocol_session_policy;
pub(crate) use expression::package_node_reads_diagnostic;
pub(crate) use expression::package_operation_footprint_diagnostic;
pub(crate) use expression::package_operation_footprint_diagnostic_selecting;
pub(crate) use expression::temporal_population_refusal;
pub(crate) use expression::OperationClause;
pub(crate) use expression::PreparedDiagnosticPointOwner;
pub use expression::PreparedDiagnosticPoints;
pub(crate) use expression::PreparedDiagnosticSelection;
pub use expression::{
    convert_text_value, evaluate_model_relation, evaluate_model_relation_transitions,
    ModelRelationEvaluation, S6aRewardEvaluator,
};
pub(crate) use expression::{evaluate_clause_set, evaluate_plan_clause_set, ClauseHost};
pub(crate) use expression::{
    evaluate_clause_set_policy, evaluate_hyper_holds_with_component_bindings,
    evaluate_model_relation_tuple, ClauseSetPolicy,
};
pub(crate) use expression::{
    evaluate_join_predicate_with_points_diagnostic,
    evaluate_operation_contract_frame_with_points_diagnostic,
    evaluate_owned_package_protocol_frame_with_points_diagnostic,
    evaluate_prepared_package_state_clause_frame_with_points_diagnostic,
    evaluate_protocol_slot_with_points_diagnostic,
    evaluate_state_clause_frame_with_points_diagnostic,
};
pub use expression::{
    ClockOriginUnavailable, HistoryUnresolved, ModelQueryRefusal, NamedPopulationIncomplete,
    NavigationRefusal, NonintegralNarrowing, ObjectFieldIllTyped, OnlyNotOneCause,
    UnsupportedConstruct,
};

/// FSpec FR-144 canonical key order of two map keys. Float keys use their
/// membership identity's IEEE total order; integer and decimal keys use their
/// mathematical ordering through `compare_keys`, under the caller's bounds.
///
/// # Errors
/// The kernel stop of the bounded key comparison.
pub(crate) fn compare_map_keys(
    left: &Value,
    right: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<std::cmp::Ordering>, Stop> {
    match (left, right) {
        (Value::Float(left), Value::Float(right)) => {
            Ok(Some(left.total_order_key().cmp(&right.total_order_key())))
        }
        _ => filament_exact::compare_keys(left, right, bounds, storage),
    }
}

/// The value of the entry of `map` whose key equals `key` in FSpec FR-144
/// canonical key order: an entry is located by its key's canonical key, so no
/// member is walked or tested.
///
/// # Errors
/// The kernel stop of a bounded key comparison.
pub(crate) fn map_entry<'m>(
    map: &'m MapValue,
    key: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<&'m Value>, Stop> {
    for (held, value) in map.entries() {
        if compare_map_keys(held, key, bounds, storage)? == Some(std::cmp::Ordering::Equal) {
            return Ok(Some(value));
        }
    }
    Ok(None)
}

/// Map entries in FSpec FR-144 canonical key order. Float keys use their
/// membership identity's IEEE total order; integer and decimal keys use their
/// mathematical ordering through `compare_keys`. `None` when two keys are
/// incomparable.
///
/// # Errors
/// The kernel stop of a bounded key comparison, or the allocation stop of
/// the entry list.
pub(crate) fn ordered_map_entries<'m>(
    map: &'m MapValue,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Vec<&'m (Value, Value)>>, Stop> {
    use std::cmp::Ordering;

    let mut entries = Vec::new();
    entries.try_reserve(map.entries().len()).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: map
                .entries()
                .len()
                .saturating_mul(std::mem::size_of::<&(Value, Value)>()),
        })
    })?;
    entries.extend(map.entries().iter());
    let mut incomparable = false;
    let mut stopped = None;
    entries.sort_unstable_by(|(left, _), (right, _)| {
        if stopped.is_some() {
            return Ordering::Equal;
        }
        match compare_map_keys(left, right, bounds, storage) {
            Ok(Some(ordering)) => ordering,
            Ok(None) => {
                incomparable = true;
                Ordering::Equal
            }
            Err(stop) => {
                stopped = Some(stop);
                Ordering::Equal
            }
        }
    });
    if let Some(stop) = stopped {
        return Err(stop);
    }
    Ok((!incomparable).then_some(entries))
}

/// Whether `interval` holds `value`, under the route's integer-size limit
/// and cancellation.
///
/// # Errors
/// The value-limit or cancellation stop of the bounded membership test.
pub(crate) fn interval_contains(
    interval: &IntegerInterval,
    value: &Integer,
    bounds: &Bounds,
) -> Result<bool, Stop> {
    interval
        .try_contains_bounded(value, bounds.limits().integer_bits, bounds.cancel())
        .map_err(membership_stop)
}

/// The stop a bounded membership test reports instead of an answer.
pub(crate) fn membership_stop(failure: NumericMembershipFailure) -> Stop {
    use filament_exact::{LimitKind, Needed};
    match failure {
        NumericMembershipFailure::UnsupportedSize {
            measured_bits,
            limit_bits,
            ..
        } => Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: limit_bits,
            needed: Needed::Exact(measured_bits),
        },
        NumericMembershipFailure::Cancelled(cause) => Stop::Cancelled { cause },
    }
}

// `CheckedPackageEvaluation` is the trait that carries `call` and `evaluate`
// over the foreign-to-`value` `CheckedPackage` typestate, since an inherent
// impl here is E0116: `CheckedPackage` is `fsl-package`'s own type (X-7).
#[cfg(feature = "test-support")]
pub use expression::chain_oracle;
#[cfg(feature = "test-support")]
pub use expression::collection_write::oracle as collection_write_oracle;
pub use expression::collection_write::{Provenance, WrittenCollection};
pub(crate) use expression::evaluate_activation_guard_at_absent_key_with_reference_bindings;
pub(crate) use expression::evaluate_activation_guard_with_reference_bindings;
pub(crate) use expression::evaluate_bare_hyper_holds_with_component_bindings;
pub(crate) use expression::evaluate_bare_join_predicate;
pub(crate) use expression::evaluate_capture_with_reference_bindings;
pub(crate) use expression::evaluate_generated_package_protocol_proof;
pub use expression::evaluate_holds_traced_at_claim;
pub(crate) use expression::evaluate_join_predicate;
pub(crate) use expression::evaluate_over_admitted_environment;
pub(crate) use expression::evaluate_prepared_package_join_with_points_diagnostic;
pub(crate) use expression::evaluate_state_clause_with_types_and_session as evaluate_bare_state_clause_with_session;
pub(crate) use expression::evaluate_state_predicate_at_absent_key_with_reference_bindings;
pub(crate) use expression::evaluate_state_predicate_with_reference_bindings;
pub use expression::object_environment_refusal;
pub use expression::post_targets::{PostField, PostTarget, PostTargets};
pub use expression::reader_callable_parameters;
pub(crate) use expression::record_targets;
pub use expression::{
    admit_arguments, call_checked_package_with_session_limits, evaluate_activation_guard,
    evaluate_activation_guard_at_absent_key, evaluate_bare_source_operation_clause,
    evaluate_bare_value_invariant_selection, evaluate_capture, evaluate_clause_with_session_limits,
    evaluate_closed_with_frame, evaluate_history_update, evaluate_operation_contract,
    evaluate_plan_body, evaluate_plan_node, evaluate_protocol_slot, evaluate_refinement_row,
    evaluate_reward, evaluate_source_operation_clause, evaluate_state_predicate,
    evaluate_state_predicate_at_absent_key, evaluate_state_predicate_with,
    evaluate_terminal_predicate, expression_locus, input_refusal_code, refusal_record,
    supplied_stop_cause, supplied_stop_code, undefined_contract_code,
    AdmittedEvaluationViewEvaluation, ApplicationObservation, ApplicationObservationOptions,
    BareSourceOperationEvaluationFailure, BareValueInvariantFailure, CheckedPackageEvaluation,
    ClauseEvaluation, ClauseRead, ClauseSetEntry, ClauseSetEvaluation, ClauseSetOutcome,
    ComparisonReport, FrameEvaluation, HoldsAtom, HoldsBinders, PackageClosure, PackageTask,
    ProtocolReferenceOccurrence, ProtocolSlot, ProtocolSlotEvaluation, ProtocolSuppliedValue,
    ProtocolSupply, Separation, SeparationStep, StopReport, SuppliedValue, TemporalUseFailure,
    ValueInvariantEvaluation, ValueInvariantEvaluationFailure, ValueInvariantOutcome,
    ValueInvariantResult, WitnessClaim,
};
pub use expression::{bare_evaluate_frame, PackageOperations, ProjectedReward};
pub use expression::{
    bare_evaluate_selected_protocol_slot, evaluate_bare_expression, evaluate_bare_refinement_row,
    evaluate_bare_refinement_row_with_types,
};
pub(crate) use expression::{
    bare_post_targets, evaluate_bare_probability_predicate, evaluate_bare_state_graph_predicate,
    evaluate_bare_terminal_predicate, package_constraint_reads, package_guard_reads,
    package_node_reads, package_operation_footprint, package_slot_reads, package_term_reads,
    selection_stop, source_post_targets, ProjectedClause, StateGraphOver,
};
pub(crate) use expression::{evaluate_guard_at_claim, evaluate_holds_at_claim};
pub(crate) use expression::{
    evaluate_model_holds_for_use_with_types as evaluate_bare_model_holds_for_use_with_types,
    evaluate_model_holds_with_types as evaluate_bare_model_holds_with_types,
};
pub use expression::{
    ConsequentContext, ConsequentContextKind, ConsequentContextRef, ConsequentObservation,
    ConsequentObservationLimits, ConsequentObservationRefusal, ConsequentState, ObservedConsequent,
};

pub use expression::{plan_is_step_sum, plan_reads_field};

pub use expression::plan_nodes;

pub use expression::PlanTerms;

#[cfg(test)]
mod map_order_tests {
    use super::{map_entry, ordered_map_entries};
    use crate::test_support::{built, context};
    use filament_exact::{Integer, MapType, Value, ValueType};
    use ix_trace_rs::trace;

    fn integer(value: i64) -> Value {
        Value::Integer(Integer::from(value))
    }

    fn map(entries: &[(i64, i64)]) -> filament_exact::ValueArc<filament_exact::MapValue> {
        let map_type = MapType::new(ValueType::Integer, ValueType::Integer, None)
            .expect("an integer key is scalar");
        let entries = entries
            .iter()
            .map(|(key, value)| (integer(*key), integer(*value)))
            .collect();
        match crate::test_support::map(map_type, entries).expect("distinct keys") {
            Value::Map(map) => map,
            other => panic!("a map value, not {other:?}"),
        }
    }

    fn whole(value: &Value) -> Integer {
        let (bounds, storage) = context();
        match value {
            Value::Integer(value) => built(value.checked_copy(&bounds, &storage)),
            other => panic!("an Integer, not {other:?}"),
        }
    }

    /// FR-650-AC-17: a walk of a map visits its entries in the mathematical
    /// key order, so key 9 comes before key 10, although the run form array
    /// sorts the spelling of 10 before that of 9.
    #[trace("TC-2950", "FR-650-AC-17")]
    #[test]
    fn a_map_walk_visits_values_in_mathematical_key_order() {
        let (bounds, storage) = context();
        let held = map(&[(10, 100), (9, 90)]);
        let walked: Vec<Integer> = built(ordered_map_entries(&held, &bounds, &storage))
            .expect("integer keys are ordered")
            .into_iter()
            .map(|(_, value)| whole(value))
            .collect();
        assert_eq!(walked, vec![Integer::from(90_i64), Integer::from(100_i64)]);
        assert_eq!(
            whole(
                built(map_entry(&held, &integer(10), &bounds, &storage)).expect("key 10 is held")
            ),
            Integer::from(100_i64)
        );
        assert!(built(map_entry(&held, &integer(11), &bounds, &storage)).is_none());
    }
}
